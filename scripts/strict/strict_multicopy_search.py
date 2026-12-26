"""Probe the exact multi-copy hypothesis needed by the Duan construction.

We seek three local channels Phi_i such that

    (Phi_A tensor Phi_B tensor Phi_C)(rho_A1B1C1 tensor rho_A2B2C2)
        = sigma_A1B1C1 tensor sigma_A2B2C2,

with sigma GME.  Success would turn the Duan construction into strict
single-copy GME catalysis.  Failure of this numerical search is not a proof.
"""

from __future__ import annotations

import numpy as np

from gme_compression_search import source_state, two_copy_state
from local_channel_feasibility import (
    D,
    apply_channels_explicit,
    ghz,
    identity_choi,
    solve,
)


def reorder_two_copies(state: np.ndarray) -> np.ndarray:
    # A1 B1 C1 A2 B2 C2 -> A1 A2 B1 B2 C1 C2.
    return two_copy_state(state)


def target_state(sigma: np.ndarray) -> np.ndarray:
    # two_copy_state also forms sigma tensor sigma internally.
    return two_copy_state(sigma)


def main():
    rho, _ = source_state(q=0.06)
    rho2 = reorder_two_copies(rho)
    g = ghz()
    product0 = np.zeros((8, 8), dtype=complex)
    product0[0, 0] = 1.0

    # The GHZ-fidelity witness certifies GME for every q > 1/2.  High-entropy
    # targets are more plausible outputs of a deterministic local channel.
    identity = np.eye(8, dtype=complex) / 8
    for q in (0.51, 0.55, 0.7):
        sigma = q * g + (1 - q) * identity
        target = target_state(sigma)
        js = [identity_choi() for _ in range(3)]
        print(f'--- target q={q} ---')
        js = solve(rho2, target, js, sweeps=15, solver='SCS')
        out = apply_channels_explicit(rho2, js)
        print('residual=', np.linalg.norm(out - target))


if __name__ == '__main__':
    main()
