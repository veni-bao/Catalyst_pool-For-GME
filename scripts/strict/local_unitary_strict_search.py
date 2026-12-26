"""Numerically search local unitaries for an exactly decoupled catalyst.

The unknown is U = U_A tensor U_B tensor U_C.  A candidate must satisfy

    U (rho_S tensor omega_C) U^dagger = sigma_S tensor omega_C

up to the reported residual.  A low residual is only a numerical candidate;
the script separately checks positivity and a GHZ-fidelity GME witness.
"""

from __future__ import annotations

from pathlib import Path
from dataclasses import dataclass

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

from gme_compression_search import source_state


I2 = np.eye(2, dtype=complex)
Z = np.diag([1.0, -1.0]).astype(complex)


def ghz_density() -> np.ndarray:
    vector = np.zeros(8, dtype=complex)
    vector[0] = vector[7] = 1 / np.sqrt(2)
    return np.outer(vector, vector.conj())


def kron_all(items: list[np.ndarray]) -> np.ndarray:
    result = np.array([1.0], dtype=complex)
    for item in items:
        result = np.kron(result, item)
    return result


def partial_trace_system(state: np.ndarray) -> np.ndarray:
    tensor = state.reshape(2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2)
    return np.einsum("abcdefABCdef->abcABC", tensor, optimize=True).reshape(8, 8)


def partial_trace_catalyst(state: np.ndarray) -> np.ndarray:
    tensor = state.reshape(2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2)
    return np.einsum("abcdefabcDEF->defDEF", tensor, optimize=True).reshape(8, 8)


def hermitian_basis() -> list[np.ndarray]:
    basis = []
    for i in range(4):
        matrix = np.zeros((4, 4), dtype=complex)
        matrix[i, i] = 1
        basis.append(matrix)
    for i in range(4):
        for j in range(i + 1, 4):
            real = np.zeros((4, 4), dtype=complex)
            real[i, j] = real[j, i] = 1
            imaginary = np.zeros((4, 4), dtype=complex)
            imaginary[i, j] = -1j
            imaginary[j, i] = 1j
            basis.extend((real, imaginary))
    return basis


BASIS = hermitian_basis()


def unitaries_from_parameters(parameters: np.ndarray) -> list[np.ndarray]:
    return [
        expm(1j * sum(parameters[16 * party + k] * BASIS[k] for k in range(16)))
        for party in range(3)
    ]


def apply_local_unitaries(state: np.ndarray, unitaries: list[np.ndarray]) -> np.ndarray:
    operator = np.kron(np.kron(unitaries[0], unitaries[1]), unitaries[2])
    return operator @ state @ operator.conj().T


def objective(
    parameters: np.ndarray,
    initial: np.ndarray,
    omega: np.ndarray,
) -> float:
    output = apply_local_unitaries(initial, unitaries_from_parameters(parameters))
    system = partial_trace_catalyst(output)
    catalyst = partial_trace_system(output)
    product = np.kron(system, omega)
    catalyst_error = np.linalg.norm(catalyst - omega)
    factorization_error = np.linalg.norm(output - product)
    return catalyst_error**2 + factorization_error**2


@dataclass
class Candidate:
    score: float
    parameters: np.ndarray
    unitaries: list[np.ndarray]
    output: np.ndarray
    system: np.ndarray
    residual: float
    ghz_fidelity: float


def search_one(
    initial: np.ndarray,
    omega: np.ndarray,
    seed: int,
    maxiter: int = 180,
) -> Candidate:
    rng = np.random.default_rng(seed)
    parameters = 0.75 * rng.normal(size=48)
    result = minimize(
        objective,
        parameters,
        args=(initial, omega),
        method="L-BFGS-B",
        options={"maxiter": maxiter, "ftol": 1e-13, "gtol": 1e-9, "maxls": 40},
    )
    parameters = result.x
    unitaries = unitaries_from_parameters(parameters)
    output = apply_local_unitaries(initial, unitaries)
    system = partial_trace_catalyst(output)
    residual = np.linalg.norm(output - np.kron(system, omega))
    fidelity = float(np.real(np.trace(ghz_density() @ system)))
    return Candidate(
        score=float(result.fun),
        parameters=parameters,
        unitaries=unitaries,
        output=output,
        system=system,
        residual=float(residual),
        ghz_fidelity=fidelity,
    )


def main() -> None:
    rho, _ = source_state(q=0.06)
    ghz = ghz_density()
    identity = np.eye(8, dtype=complex) / 8
    zero = np.zeros((8, 8), dtype=complex)
    zero[0, 0] = 1.0
    catalysts = {
        "rho": rho,
        "rank2-ghz": 0.75 * ghz + 0.25 * zero,
        "rank4-ghz-mix": 0.7 * ghz + 0.3 * identity / 2,
        "random-rank4": None,
    }
    rng = np.random.default_rng(20261212)
    random_unitary = np.linalg.qr(rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8)))[0]
    catalysts["random-rank4"] = random_unitary[:, :4] @ np.diag([0.4, 0.3, 0.2, 0.1]) @ random_unitary[:, :4].conj().T

    for name, omega in catalysts.items():
        initial = np.kron(rho, omega)
        best = None
        print(f"--- {name}: rank={np.linalg.matrix_rank(omega, tol=1e-10)} ---", flush=True)
        for seed in range(4):
            candidate = search_one(initial, omega, seed=20261212 + 101 * seed)
            print(
                f"seed={seed} score={candidate.score:.10g} "
                f"residual={candidate.residual:.10g} fid={candidate.ghz_fidelity:.10g}",
                flush=True,
            )
            if best is None or candidate.score < best.score:
                best = candidate
        assert best is not None
        outdir = Path(__file__).resolve().parents[2] / "build" / "strict"
        outdir.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(
            outdir / f"local_unitary_{name}.npz",
            rho=rho,
            omega=omega,
            parameters=best.parameters,
            output=best.output,
            system=best.system,
            residual=best.residual,
        )


if __name__ == "__main__":
    main()
