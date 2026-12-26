"""Multi-start alternating-SDP probe for strict local catalysis."""

from __future__ import annotations

import numpy as np

from gme_compression_search import source_state
from local_channel_feasibility import apply_channels_explicit, ghz, group_system_catalyst, identity_choi, solve


def random_isometry(rng: np.random.Generator, rows: int, cols: int) -> np.ndarray:
    matrix = rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))
    q, _ = np.linalg.qr(matrix)
    return q[:, :cols]


def isometry_choi(isometry: np.ndarray, dimension: int = 4) -> np.ndarray:
    # isometry maps input (row) to output x environment.
    choi_tensor = np.zeros((dimension, dimension, dimension, dimension), dtype=complex)
    for out_row in range(dimension):
        for in_row in range(dimension):
            for out_col in range(dimension):
                for in_col in range(dimension):
                    choi_tensor[out_row, in_row, out_col, in_col] = np.sum(
                        isometry[out_row * dimension : (out_row + 1) * dimension, in_row]
                        * isometry[
                            out_col * dimension : (out_col + 1) * dimension, in_col
                        ].conj()
                    )
    return choi_tensor.reshape(dimension * dimension, dimension * dimension)


def main() -> None:
    rng = np.random.default_rng(260918570)
    rho, _ = source_state(q=0.06)
    g = ghz()
    zero = np.diag([1, 0, 0, 0, 0, 0, 0, 0])
    one = np.diag([0, 1, 0, 0, 0, 0, 0, 0])
    # GHZ fidelity 0.60. Negativity 0.10 on each cut, below the source's.
    sigma = 0.2 * g + 0.8 * zero
    catalysts = {
        "rank-2": 0.75 * g + 0.25 * zero,
        "rank-3": 0.75 * g + 0.125 * zero + 0.125 * one,
    }
    for name, omega in catalysts.items():
        initial = group_system_catalyst(rho, omega)
        target = group_system_catalyst(sigma, omega)
        starts = {
            "identity": [identity_choi() for _ in range(3)],
            "random": [isometry_choi(random_isometry(rng, 16, 4)) for _ in range(3)],
        }
        for label, channels in starts.items():
            channels = solve(initial, target, channels, sweeps=5, verbose=False, solver="SCS")
            output = apply_channels_explicit(initial, channels)
            residual = np.linalg.norm(output - target)
            choi_min = min(np.linalg.eigvalsh(choi).min() for choi in channels)
            tp_error = max(
                np.linalg.norm(np.trace(choi.reshape(4, 4, 4, 4), axis1=0, axis2=2) - np.eye(4))
                for choi in channels
            )
            print(
                f"{name} {label}: residual={residual:.12g}, "
                f"min_choi_eig={choi_min:.3g}, tp_error={tp_error:.3g}",
                flush=True,
            )


if __name__ == "__main__":
    main()
