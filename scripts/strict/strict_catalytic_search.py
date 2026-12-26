"""Search for a party-local unitary strict GME catalysis.

Convention: qubits are ordered
  S_A, S_B, S_C, C_A, C_B, C_C.
Each party applies a random circuit to its pair (S_i, C_i).
We start from sigma_S (GHZ) tensor omega_C (GHZ), apply U^dagger,
and test whether the resulting system marginal rho is biseparable.
"""
from __future__ import annotations
import numpy as np

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
S = np.diag([1, 1j]).astype(complex)


def kron_all(xs):
    out = np.array([1.0], dtype=complex)
    for x in xs:
        out = np.kron(out, x)
    return out


def op_on(n, op, targets):
    """Operator on n qubits, op acts on target indices (same order)."""
    d = 1 << len(targets)
    out = np.zeros((1 << n, 1 << n), dtype=complex)
    # Insert op at sorted target positions in chosen order.
    full = np.kron(op, np.eye(1, dtype=complex))
    # Build via explicit basis to avoid fragile tensor placement.
    for col in range(1 << n):
        for row_op in range(d):
            for col_op in range(d):
                a = op[row_op, col_op]
                if abs(a) == 0:
                    continue
                col_bits = [(col >> (n - 1 - j)) & 1 for j in range(n)]
                ok = True
                for q, t in enumerate(targets):
                    bit = (row_op >> (len(targets) - 1 - q)) & 1
                    if col_bits[t] != bit:
                        ok = False
                        break
                if not ok:
                    continue
                row_bits = col_bits[:]
                for q, t in enumerate(targets):
                    row_bits[t] = (row_op >> (len(targets) - 1 - q)) & 1
                row = 0
                for bit in row_bits:
                    row = (row << 1) | bit
                out[row, col] += a
    return out


def local_pair_unitary(local_ops):
    """local_ops: iterable of 2-qubit unitaries for parties A,B,C."""
    # Global qubit order S_A,S_B,S_C,C_A,C_B,C_C.
    U = np.eye(64, dtype=complex)
    for p, u in enumerate(local_ops):
        U = U @ op_on(6, u, [p, p + 3])
    return U


def ghz3():
    v = np.zeros(8, dtype=complex)
    v[0] = v[7] = 1 / np.sqrt(2)
    return np.outer(v, v.conj())


def marginal(rho, keep):
    """Trace out all qubits except `keep` (indices in their original order)."""
    current = [0, 1, 2, 3, 4, 5]
    t = rho.reshape([2] * 12)
    while len(current) > len(keep):
        # Drop the last unwanted qubit and keep the tensor axes synchronized.
        j = max(q for q in current if q not in keep)
        pos = current.index(j)
        t = np.trace(t, axis1=pos, axis2=pos + len(current))
        current.pop(pos)
    d = 1 << len(keep)
    return t.reshape(d, d)


def partial_transpose(rho, dims, keep):
    n = len(dims)
    t = rho.reshape(dims + dims)
    for j in keep:
        t = t.swapaxes(j, j + n)
    return t.reshape(rho.shape)


def random_clifford_2q(rng):
    # Random circuit over CNOT, single-qubit H/S/Pauli.
    U = np.eye(4, dtype=complex)
    for _ in range(rng.integers(2, 9)):
        kind = rng.integers(0, 4)
        if kind == 0:
            gate = H
            target = int(rng.integers(0, 2))
        elif kind == 1:
            gate = S
            target = int(rng.integers(0, 2))
        elif kind == 2:
            gate = [I, X, Y, Z][int(rng.integers(0, 4))]
            target = int(rng.integers(0, 2))
        else:
            U = np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]], dtype=complex) @ U
            continue
        U = np.kron(gate, np.eye(2)) @ U if target == 0 else np.kron(np.eye(2), gate) @ U
    return U


def main():
    rng = np.random.default_rng(20261212)
    ghz = ghz3()
    product = np.zeros((8, 8), dtype=complex)
    product[0, 0] = 1.0
    # A rank-deficient GME catalyst: mostly GHZ, with a small product component.
    q = 0.1
    omega = q * ghz + (1 - q) * product
    sigma = ghz
    out = np.kron(sigma, omega)  # S_A S_B S_C C_A C_B C_C
    best = None
    for trial in range(10000):
        U = local_pair_unitary([random_clifford_2q(rng) for _ in range(3)])
        initial = U.conj().T @ out @ U
        rho = marginal(initial, (0, 1, 2))
        om = marginal(initial, (3, 4, 5))
        if np.linalg.norm(om - omega) > 1e-8:
            continue
        # Cheap diagnostics: GHZ fidelity and negativity with each cut.
        fid = float(np.real(np.trace(ghz @ rho)))
        negs = []
        for cut in ((0,), (1,), (2,)):
            pt = partial_transpose(rho, (2,2,2), cut)
            negs.append(float(np.sum(np.abs(np.linalg.eigvalsh((pt + pt.conj().T)/2))) - 1) / 2)
        score = max(negs)
        if trial % 100 == 0:
            print(trial, 'fid', fid, 'neg', negs, 'rank', np.linalg.matrix_rank(rho, tol=1e-9))
        if best is None or score < best[0]:
            best = (score, fid, U.copy())
    print('best', best[0], best[1])


if __name__ == '__main__':
    main()
