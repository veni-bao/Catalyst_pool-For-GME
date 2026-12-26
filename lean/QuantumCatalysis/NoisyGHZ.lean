import Lean

namespace QuantumCatalysis

abbrev ThreeQubitMatrix := Fin 8 → Fin 8 → Rat

/-- Transpose party A in the computational basis ABC, with A the high bit. -/
def partialTransposeA (matrix : ThreeQubitMatrix) (i j : Fin 8) : Rat :=
  matrix ⟨4 * (j.val / 4) + i.val % 4, by omega⟩
    ⟨4 * (i.val / 4) + j.val % 4, by omega⟩

/-- Source in the prior SDP: two equally weighted families related by A/B
exchange, plus probability 3/50 on |001> and |110>. The identical phases
in each family have already been summed into real rational entries. -/
def starekSource (i j : Fin 8) : Rat :=
  if i == j then
    if i == 0 || i == 7 then 94 / 400
    else if i == 1 || i == 6 then 12 / 400
    else 47 / 400
  else if (i == 0 && j == 7) || (i == 7 && j == 0) then 94 / 400
  else 0

/-- The two A|BC vectors before the 1/2 amplitude factor have support
0, 3, 4, 7. They have the same sign at 0, 7 and opposite signs at 3, 4. -/
private def edgePair (i j : Fin 8) : Int :=
  let supported := fun (k : Fin 8) => k == 0 || k == 3 || k == 4 || k == 7
  let sign := fun (k : Fin 8) => if k == 3 || k == 4 then (-1 : Int) else 1
  if supported i && supported j then 1 + sign i * sign j else 0

/-- Partywise phase gate sqrt(Z) tensor sqrt(Z) tensor Z. -/
private def localPhase (i : Fin 8) : Int × Int :=
  match i.val with
  | 1 | 6 => (-1, 0)
  | 2 | 4 => (0, 1)
  | 3 | 5 => (0, -1)
  | _ => (1, 0)

/-- Sum of the two projectors and their two phase-rotated projectors,
before dividing by four to normalize the original vectors. -/
private def edgeFamily (i j : Fin 8) : Int × Int :=
  let (a, b) := localPhase i
  let (c, d) := localPhase j
  (edgePair i j * (1 + a * c + b * d), edgePair i j * (b * c - a * d))

private def swapAB (i : Fin 8) : Fin 8 :=
  ⟨4 * ((i.val / 2) % 2) + 2 * (i.val / 4) + i.val % 2, by omega⟩

/-- Each of the eight normalized projectors has weight 47/400.
The two additional basis projectors have weight 12/400. -/
theorem starek_source_from_ensemble :
    ∀ i j,
      let first := edgeFamily i j
      let second := edgeFamily (swapAB i) (swapAB j)
      let noise : Rat := if i == j && (i == 1 || i == 6) then 12 / 400 else 0
      first.2 + second.2 = 0 ∧
        (47 / 1600 : Rat) * ((first.1 + second.1 : Int) : Rat) + noise =
          starekSource i j := by
  decide +kernel

/-- Diagonal entries plus a single off-diagonal pair, on |011>, |100>. -/
def transposeBlock (diagonal : Fin 8 → Rat) (offDiagonal : Rat)
    (i j : Fin 8) : Rat :=
  if i == j then diagonal i
  else if (i == 3 && j == 4) || (i == 4 && j == 3) then offDiagonal
  else 0

theorem starek_transpose_block :
    ∀ i j, partialTransposeA starekSource i j =
      transposeBlock (fun k => starekSource k k) (94 / 400) i j := by decide +kernel

/-- For a symmetric two-by-two block with diagonal a and off-diagonal b,
the vectors (1,1) and (1,-1) give eigenvalues a+b and a-b. -/
def blockEigenvalues (a b : Rat) : Rat × Rat := (a + b, a - b)

theorem starek_block_eigenvalues :
    blockEigenvalues (starekSource 3 3) (94 / 400) = (141 / 400, -47 / 400) := by
  decide +kernel

theorem source_other_diagonal_nonnegative (i : Fin 8) : 0 ≤ starekSource i i := by
  revert i
  decide +kernel

/-- q times the GHZ projector plus (1-q) times the normalized identity. -/
def noisyGHZ (q : Rat) (i j : Fin 8) : Rat :=
  (if i == j then (1 - q) / 8 else 0) +
  (if (i.val == 0 || i.val == 7) && (j.val == 0 || j.val == 7) then q / 2 else 0)

theorem noisy_ghz_transpose_block (q : Rat) (i j : Fin 8) :
    partialTransposeA (noisyGHZ q) i j =
      transposeBlock (fun k => noisyGHZ q k k) (q / 2) i j := by
  have indices : ∀ (i j : Fin 8),
      ((i.val == j.val) =
        ((4 * (j.val / 4) + i.val % 4) == (4 * (i.val / 4) + j.val % 4))) := by
    decide
  have ghzEntries : ∀ (i j : Fin 8),
      ((((4 * (j.val / 4) + i.val % 4) == 0) || ((4 * (j.val / 4) + i.val % 4) == 7)) &&
        (((4 * (i.val / 4) + j.val % 4) == 0) || ((4 * (i.val / 4) + j.val % 4) == 7))) =
      (((i.val == j.val) && (i.val == 0 || i.val == 7)) ||
        ((i.val == 3 && j.val == 4) || (i.val == 4 && j.val == 3))) := by
    decide
  unfold partialTransposeA noisyGHZ transposeBlock
  change
    (if (4 * (j.val / 4) + i.val % 4) == (4 * (i.val / 4) + j.val % 4)
      then (1 - q) / 8 else 0) +
      (if (((4 * (j.val / 4) + i.val % 4) == 0) ||
          ((4 * (j.val / 4) + i.val % 4) == 7)) &&
          (((4 * (i.val / 4) + j.val % 4) == 0) ||
           ((4 * (i.val / 4) + j.val % 4) == 7)) then q / 2 else 0) = _
  rw [← indices, ghzEntries]
  by_cases h : i = j
  · subst j
    have hBool : ∀ k : Fin 8, ((k.val == 3 && k.val == 4) || (k.val == 4 && k.val == 3)) = false := by
      decide
    simp [hBool]
  · have hv : (i.val == j.val) = false := by
      simpa using (show i.val ≠ j.val from fun heq => h (Fin.ext heq))
    have hbool : (i == j) = false := by simpa using h
    change _ = if i == j then _ else if
      (i.val == 3 && j.val == 4) || (i.val == 4 && j.val == 3) then q / 2 else 0
    simp [hv, hbool, Rat.zero_add]

theorem noisy_ghz_block_smaller_eigenvalue (q : Rat) :
    (blockEigenvalues (noisyGHZ q 3 3) (q / 2)).2 = (1 - 5 * q) / 8 := by
  simp [blockEigenvalues, noisyGHZ]
  grind

/-- If the output is strictly factorized, multiplicativity of the positive
partial-transpose trace norm cancels the catalyst. These are the resulting
rational bounds, once the block eigenvalues give the two negativities. -/
theorem noisy_ghz_visibility_bound (q : Rat)
    (hneg : (5 * q - 1) / 8 ≤ (47 : Rat) / 400) :
    q ≤ (97 : Rat) / 250 := by
  grind

theorem noisy_ghz_witness_exceeds_source (q : Rat) (hwitness : (3 : Rat) / 7 < q) :
    ¬ ((5 * q - 1) / 8 ≤ (47 : Rat) / 400) := by
  intro hneg
  have hbound := noisy_ghz_visibility_bound q hneg
  grind

/-- The catalyst partial-transpose trace norm is positive. Cancelling it
from the multiplicative trace norm gives a catalyst-independent obstruction. -/
theorem noisy_ghz_excluded_by_trace_norm (q catalystNorm : Rat)
    (hcatalyst : 0 < catalystNorm)
    (hwitness : (3 : Rat) / 7 < q)
    (hmono : (1 + 2 * ((5 * q - 1) / 8)) * catalystNorm ≤
      (1 + 2 * ((47 : Rat) / 400)) * catalystNorm) : False := by
  have hcancel := Rat.le_of_mul_le_mul_right hmono hcatalyst
  apply noisy_ghz_witness_exceeds_source q hwitness
  grind

/-- Residual lower bound at q = 0.51 for the prior 64-by-64 SDP. The factor
eight converts the Frobenius norm to trace norm, and the catalyst norm is
bounded below by one. -/
theorem noisy_ghz_seed_residual (residual : Rat)
    (hgap : 2 * (((5 : Rat) * (51 / 100) - 1) / 8 - 47 / 400) ≤ 8 * residual) :
    (61 : Rat) / 3200 ≤ residual := by
  grind

end QuantumCatalysis
