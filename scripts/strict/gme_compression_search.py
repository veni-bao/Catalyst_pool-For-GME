"""Search for a one-copy GME compression of two activatable copies.

The source is the robust three-qubit state from arXiv:2510.12457.  We look
for local maps from two qubits to one qubit that maximize the GHZ fidelity of
the normalized compressed state.  A value above 1/2 certifies GME.
"""

from __future__ import annotations

import numpy as np
from scipy.linalg import eigh


KET_PLUS = np.array([1.0, 1.0], dtype=complex) / np.sqrt(2.0)
KET_MINUS = np.array([1.0, -1.0], dtype=complex) / np.sqrt(2.0)
ROOT_Z = np.diag([1.0, 1.0j])
Z = np.diag([1.0, -1.0])


def kron_all(items):
    out = np.array([1.0], dtype=complex)
    for item in items:
        out = np.kron(out, item)
    return out


def swap_ab(psi: np.ndarray) -> np.ndarray:
    return psi.reshape(2, 2, 2).transpose(1, 0, 2).reshape(8)


def source_state(q: float = 0.06):
    phi_plus = np.array([1.0, 0.0, 0.0, 1.0], dtype=complex) / np.sqrt(2.0)
    phi_minus = np.array([1.0, 0.0, 0.0, -1.0], dtype=complex) / np.sqrt(2.0)
    states = [
        kron_all([KET_PLUS, phi_plus]),
        kron_all([KET_MINUS, phi_minus]),
    ]
    phase = kron_all([ROOT_Z, ROOT_Z, Z])
    states += [phase @ psi for psi in states]
    states += [swap_ab(psi) for psi in states[:4]]

    a8 = np.zeros(8, dtype=complex); a8[1] = 1.0
    a9 = np.zeros(8, dtype=complex); a9[6] = 1.0
    rho = (1.0 - q) / 8.0 * sum(np.outer(psi, psi.conj()) for psi in states)
    rho += q / 2.0 * sum(np.outer(psi, psi.conj()) for psi in (a8, a9))
    return rho, states


def two_copy_state(rho: np.ndarray) -> np.ndarray:
    # Reorder A1 B1 C1 A2 B2 C2 -> A1 A2 B1 B2 C1 C2.
    matrix = np.kron(rho, rho)
    permutation = [0, 3, 1, 4, 2, 5]
    P = np.zeros((64, 64), dtype=complex)
    for basis in range(64):
        bits = [(basis >> (5 - q)) & 1 for q in range(6)]
        target = 0
        for q in permutation:
            target = (target << 1) | bits[q]
        P[target, basis] = 1.0
    return P @ matrix @ P.T


def basis_map(output_row: int, input_column: int) -> np.ndarray:
    result = np.zeros((2, 4), dtype=complex)
    result[output_row, input_column] = 1.0
    return result


def full_map(ks) -> np.ndarray:
    return np.kron(np.kron(ks[0], ks[1]), ks[2])


def optimize(rho2: np.ndarray, trials: int = 30, sweeps: int = 20):
    ghz = np.zeros(8, dtype=complex)
    ghz[0] = ghz[7] = 1 / np.sqrt(2)
    rng = np.random.default_rng(20261212)
    best = (-1.0, None)
    for trial in range(trials):
        ks = [rng.normal(size=(2, 4)) + 1j * rng.normal(size=(2, 4))
              for _ in range(3)]
        ks = [k / np.sqrt(np.linalg.norm(k, 'fro') ** 2) for k in ks]
        for _sweep in range(sweeps):
            for party in range(3):
                other = ks.copy()
                other[party] = np.eye(4, dtype=complex)
                H = np.zeros((8, 8), dtype=complex)
                S = np.zeros((8, 8), dtype=complex)
                for r in range(2):
                    for a in range(4):
                        Ka = basis_map(r, a)
                        ia = 2 * a + r
                        for s in range(2):
                            for b in range(4):
                                Kb = basis_map(s, b)
                                ib = 2 * b + s
                                full_a, full_b = [], []
                                for p in range(3):
                                    full_a.append(Ka if p == party else other[p])
                                    full_b.append(Kb if p == party else other[p])
                                Ma = full_map(full_a)
                                Mb = full_map(full_b)
                                H[ia, ib] = (ghz.conj() @ Mb @ rho2
                                             @ Ma.conj().T @ ghz)
                                S[ia, ib] = np.trace(Mb @ rho2
                                                     @ Ma.conj().T)
                vals, vecs = eigh(H, S)
                k = vecs[:, np.argmax(vals)].reshape(2, 4)
                ks[party] = k / np.sqrt(np.linalg.norm(k, 'fro') ** 2)
        out = full_map(ks) @ rho2 @ full_map(ks).conj().T
        fid = np.real(ghz.conj() @ out @ ghz) / np.real(np.trace(out))
        if fid > best[0]:
            best = (fid, [k.copy() for k in ks])
        print(f'trial={trial:02d} fidelity={fid:.9f}')
    return best


def optimize_unnormalized(rho2: np.ndarray, trials: int = 100, sweeps: int = 30):
    """Maximize the unnormalised GHZ fidelity with local row isometries.

    The local maps are completed by an orthogonal failure flag.  A value above
    1/2 is therefore a direct GME-witness value for the deterministic flagged
    output.
    """
    ghz = np.zeros(8, dtype=complex)
    ghz[0] = ghz[7] = 1 / np.sqrt(2)
    rng = np.random.default_rng(20261213)
    best = (-1.0, None)
    for trial in range(trials):
        raw = [rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
               for _ in range(3)]
        ks = []
        for mat in raw:
            q, _ = np.linalg.qr(mat)
            ks.append(q[:2, :].conj())
        for _sweep in range(sweeps):
            for party in range(3):
                other = ks.copy()
                other[party] = np.eye(4, dtype=complex)
                H = np.zeros((8, 8), dtype=complex)
                for r in range(2):
                    for a in range(4):
                        Ka = basis_map(r, a)
                        ia = 2 * a + r
                        for s in range(2):
                            for b in range(4):
                                Kb = basis_map(s, b)
                                ib = 2 * b + s
                                full_a, full_b = [], []
                                for p in range(3):
                                    full_a.append(Ka if p == party else other[p])
                                    full_b.append(Kb if p == party else other[p])
                                H[ia, ib] = (ghz.conj() @ full_map(full_b) @ rho2
                                             @ full_map(full_a).conj().T @ ghz)
                H4 = np.zeros((4, 4), dtype=complex)
                for a in range(4):
                    for b in range(4):
                        H4[a, b] = sum(H[2 * a + r, 2 * b + r]
                                       for r in range(2))
                vals, vecs = np.linalg.eigh((H4 + H4.conj().T) / 2)
                ks[party] = vecs[:, np.argsort(vals)[-2:]].conj().T
        out = full_map(ks) @ rho2 @ full_map(ks).conj().T
        fid = np.real(ghz.conj() @ out @ ghz)
        prob = np.real(np.trace(out))
        if fid > best[0]:
            best = (fid, [k.copy() for k in ks], prob)
        print(f'unnorm trial={trial:03d} fidelity={fid:.9f} prob={prob:.9f}')
    return best


if __name__ == '__main__':
    rho, _ = source_state()
    print('trace=', np.trace(rho), 'rank=', np.linalg.matrix_rank(rho, tol=1e-10))
    rho2 = two_copy_state(rho)
    print('two-copy trace=', np.trace(rho2))
    fid, ks = optimize(rho2, trials=20, sweeps=10)
    print('BEST_FIDELITY=', fid)
    for i, k in enumerate(ks):
        print(f'K{i}=', repr(k))
    fid_u, ks_u, prob = optimize_unnormalized(rho2, trials=50, sweeps=12)
    print('BEST_UNNORMALIZED_FIDELITY=', fid_u, 'PROBABILITY=', prob)
    for i, k in enumerate(ks_u):
        print(f'KU{i}=', repr(k))
