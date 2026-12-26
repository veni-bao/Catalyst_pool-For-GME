"""Small reproducible probe for a strict catalytic local channel."""

from __future__ import annotations

import time

import numpy as np

from gme_compression_search import source_state
from local_channel_feasibility import apply_channels_explicit, ghz, group_system_catalyst, identity_choi, solve


def main() -> None:
    rho, _ = source_state(q=0.06)
    g = ghz()
    identity = np.eye(8, dtype=complex) / 8
    target_single = 0.51 * g + 0.49 * identity
    product = np.zeros((8, 8), dtype=complex)
    product[0, 0] = 1.0
    omega = 0.9 * g + 0.1 * identity

    for name, catalyst in (("rho", rho), ("GHZ-mix", omega), ("product", product)):
        print(f"--- catalyst {name} ---", flush=True)
        initial = group_system_catalyst(rho, catalyst)
        target = group_system_catalyst(target_single, catalyst)
        channels = [identity_choi() for _ in range(3)]
        started = time.time()
        channels = solve(
            initial, target, channels, sweeps=10, verbose=True, solver="SCS"
        )
        output = apply_channels_explicit(initial, channels)
        residual = np.linalg.norm(output - target)
        min_eig = np.linalg.eigvalsh((output + output.conj().T) / 2).min()
        print(
            f"elapsed={time.time() - started:.2f}s residual={residual:.12g} "
            f"trace={np.trace(output).real:.12g} min_eig={min_eig:.12g}",
            flush=True,
        )


if __name__ == "__main__":
    main()
