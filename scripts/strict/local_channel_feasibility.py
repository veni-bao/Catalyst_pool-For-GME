"""Alternating-SDP search for a strict catalytic local channel.

We seek local channels Phi_i on S_i C_i (each a 4-dimensional system) such
that

    (Phi_A tensor Phi_B tensor Phi_C)(rho_S tensor omega_C)
        = sigma_S tensor omega_C.

The search is only a feasibility probe.  Every accepted numerical result is
checked independently for trace preservation, positivity and factorization.
"""

from __future__ import annotations

from pathlib import Path

import numpy as np
import cvxpy as cp
from gme_compression_search import source_state


D = 4
S_DIM = 8
N = 3


def ghz():
    v = np.zeros(S_DIM, dtype=complex)
    v[0] = v[7] = 1 / np.sqrt(2)
    return np.outer(v, v.conj())


def identity_choi(d=D):
    # Sum_{a,b} |a><b| tensor |a><b|.
    j = np.zeros((d * d, d * d), dtype=complex)
    for a in range(d):
        for b in range(d):
            j[a * d + a, b * d + b] = 1.0
    return j


def group_system_catalyst(system: np.ndarray, catalyst: np.ndarray) -> np.ndarray:
    """Tensor in the order A_s,A_c,B_s,B_c,C_s,C_c used by the local channels."""
    matrix = np.kron(system, catalyst).reshape((2,) * 12)
    return matrix.transpose(0, 3, 1, 4, 2, 5, 6, 9, 7, 10, 8, 11).reshape(64, 64)


def apply_channel_in_product_state(rho, js):
    """Apply Choi matrices in (output, input) order to a party-grouped state."""
    t = rho.reshape(D, D, D, D, D, D)
    j0 = js[0].reshape(D, D, D, D)
    j1 = js[1].reshape(D, D, D, D)
    j2 = js[2].reshape(D, D, D, D)
    t = np.tensordot(t, j0, axes=([0, 3], [1, 3]))
    t = t.transpose(4, 0, 1, 5, 2, 3)
    t = np.tensordot(t, j1, axes=([1, 4], [1, 3]))
    t = t.transpose(0, 4, 1, 2, 5, 3)
    t = np.tensordot(t, j2, axes=([2, 5], [1, 3]))
    t = t.transpose(0, 1, 4, 2, 3, 5)
    return t.reshape(64, 64)


def apply_channels_explicit(rho, js):
    return apply_channel_in_product_state(rho, js)


def coefficient_matrix(rho, js, party):
    """Matrix L such that vec(out) = L @ vec(J_party)."""
    mat = np.zeros((64 * 64, D * D * D * D), dtype=complex)
    basis = []
    for k in range(D * D):
        for ell in range(D * D):
            j = np.zeros((D * D, D * D), dtype=complex)
            j[k, ell] = 1
            basis.append(j)
    for idx, jp in enumerate(basis):
        trial = js.copy()
        trial[party] = jp
        mat[:, idx] = apply_channels_explicit(rho, trial).reshape(-1)
    return mat


def choi_trace_constraint(j):
    # Choi basis indices are (output, input). Trace over output for TP.
    return cp.partial_trace(j, [D, D], axis=0) == np.eye(D)


def solve(rho, target, js, sweeps=20, verbose=True, solver='CLARABEL'):
    target_vec = target.reshape(-1)
    for sweep in range(sweeps):
        old = np.linalg.norm(apply_channels_explicit(rho, js) - target)
        for party in range(3):
            coeff = coefficient_matrix(rho, js, party)
            jv = cp.Variable((D * D, D * D), hermitian=True)
            outv = coeff @ cp.vec(jv, order='C')
            tgt = cp.Constant(target_vec)
            constraints = [
                jv >> 0,
                choi_trace_constraint(jv),
            ]
            prob = cp.Problem(cp.Minimize(cp.norm(outv - tgt, 2)), constraints)
            if solver == 'SCS':
                prob.solve(solver=cp.SCS, eps=1e-5, max_iters=30000,
                           verbose=False)
            else:
                prob.solve(solver=solver, verbose=False)
            if jv.value is None:
                raise RuntimeError(f'SDP failed at sweep {sweep}, party {party}: {prob.status}')
            js[party] = jv.value
        new = np.linalg.norm(apply_channels_explicit(rho, js) - target)
        if verbose:
            print(f'sweep={sweep:02d} residual={new:.12g}')
        if new < 1e-7 or abs(old - new) < 1e-10:
            break
    return js


def main():
    g = ghz()
    product0 = np.zeros((8, 8), dtype=complex)
    product0[0, 0] = 1.0
    # A genuinely multipartite, rank-two catalyst (q > 1/2).
    q = 0.9
    omega = q * g + (1 - q) * product0
    # The robust biseparable but non-partition-separable three-qubit source.
    rho, _ = source_state(q=0.06)
    sigma = g
    init = group_system_catalyst(rho, omega)
    target = group_system_catalyst(sigma, omega)
    js = [identity_choi() for _ in range(3)]
    js = solve(init, target, js, sweeps=30)
    out = apply_channels_explicit(init, js)
    print('final residual=', np.linalg.norm(out - target))
    print('trace=', np.trace(out))
    print('min eig=', np.linalg.eigvalsh((out + out.conj().T) / 2).min())
    outdir = Path(__file__).resolve().parents[2] / "build" / "strict"
    outdir.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(outdir / 'local_channel_candidate.npz',
                        rho=rho, omega=omega, sigma=sigma,
                        target=target, J0=js[0], J1=js[1], J2=js[2])
    for i, j in enumerate(js):
        eigs = np.linalg.eigvalsh((j + j.conj().T) / 2)
        print(f'J{i} min_eig={eigs.min():.12g} partial_trace_residual='
              f'{np.linalg.norm(np.trace(j.reshape(D,D,D,D), axis1=0, axis2=2)-np.eye(D)):.3g}')


if __name__ == '__main__':
    main()
