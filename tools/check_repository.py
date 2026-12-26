"""Audit Git's index. Check staged bytes and links, including on a fresh clone."""
from pathlib import Path, PurePosixPath
from posixpath import normpath
import re
from subprocess import check_output
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 512 * 1024
EXCLUDED = {".pdf", ".npz", ".zip", ".pyc", ".olean", ".tar", ".gz"}


def git(*args, data=None):
    return check_output(["git", *args], cwd=ROOT, input=data)


def main():
    items = {}
    for record in git("ls-files", "--stage", "-z").split(b"\0"):
        if record:
            info, name = record.decode().split("\t", 1)
            mode, oid, stage = info.split()
            if stage != "0" or mode not in ("100644", "100755"):
                raise SystemExit(f"Review index entry {name} ({mode}, stage {stage})")
            items[name] = oid
    if not items:
        raise SystemExit("No files in the index. Stage project files first.")
    oids = "".join(oid + "\n" for oid in items.values()).encode()
    sizes = list(map(int, git("cat-file", "--batch-check=%(objectsize)", data=oids).splitlines()))
    problems = []
    links = 0
    for (name, oid), size in zip(items.items(), sizes, strict=True):
        p = PurePosixPath(name)
        if (size > LIMIT or p.suffix.lower() in EXCLUDED or
                set(p.parts) & {".lake", "__pycache__", "node_modules"} or
                name == "docs/XY催化激活_学术报告.html"):
            problems.append(f"Unexpected file or size: {name} ({size} B)")
        if p.suffix.lower() not in (".md", ".html"):
            continue
        doc = git("cat-file", "blob", oid).decode("utf-8-sig")
        hrefs = re.findall(r'\]\(([^)\n]+)\)', doc) if p.suffix == ".md" else []
        hrefs += re.findall(r'(?:href|src)="([^"]+)"', doc)
        for href in hrefs:
            u = urlsplit(href)
            if u.scheme in ("https", "http", "data", "mailto") or not u.path:
                continue
            target = normpath(str(p.parent / unquote(u.path)))
            links += 1
            if target not in items:
                problems.append(f"Link not in index: {name} -> {href}")
    if problems:
        raise SystemExit("\n".join(problems))
    largest = list(items)[sizes.index(max(sizes))]
    print(f"PASS: {len(items)} files, {sum(sizes)} bytes, {links} local links. "
          f"Largest: {largest} ({max(sizes)} bytes).")


if __name__ == "__main__":
    main()
