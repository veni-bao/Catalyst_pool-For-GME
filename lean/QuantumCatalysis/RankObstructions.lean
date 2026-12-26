import Init

namespace QuantumCatalysis

/-- A nonzero pure Kraus branch with the same pure catalyst on both sides
cannot increase the system Schmidt rank across the chosen cut. -/
theorem schmidt_rank_le_of_return
    (inputRank outputRank catalystRank : Nat)
    (hcatalyst : 0 < catalystRank)
    (hbranch : outputRank * catalystRank ≤ inputRank * catalystRank) :
    outputRank ≤ inputRank :=
  Nat.le_of_mul_le_mul_right hbranch hcatalyst

/-- The input ensemble and Kraus outcome specify each nonzero output branch.
For each branch, choose a cut on which its input component had Schmidt rank one.
The same cut witnesses separability of that output branch. -/
theorem pure_catalyst_preserves_biseparable_branches
    {Branch : Type u} {Cut : Type v}
    (inputRank outputRank : Branch → Cut → Nat)
    (catalystRank : Cut → Nat)
    (hcatalyst : ∀ cut, 0 < catalystRank cut)
    (hbiseparable : ∀ branch, ∃ cut, inputRank branch cut = 1)
    (hmonotone : ∀ branch cut,
      outputRank branch cut * catalystRank cut ≤ inputRank branch cut * catalystRank cut) :
    ∀ branch, ∃ cut, outputRank branch cut ≤ 1 := by
  intro branch
  obtain ⟨cut, hcut⟩ := hbiseparable branch
  exact ⟨cut, hcut ▸ schmidt_rank_le_of_return _ _ _ (hcatalyst cut) (hmonotone branch cut)⟩

/-- For any catalyst, the Schmidt number of a state tensored with a pure
success output is the success Schmidt rank times the catalyst Schmidt number.
A supplied bound on the input Schmidt number then forbids a rank increase. -/
theorem heralded_rank_le_of_strict_return
    (inputBound successRank catalystNumber : Nat)
    (hcatalyst : 0 < catalystNumber)
    (hmonotone : successRank * catalystNumber ≤ inputBound * catalystNumber) :
    successRank ≤ inputBound :=
  schmidt_rank_le_of_return inputBound successRank catalystNumber hcatalyst hmonotone

/-- On a cut crossed by two edges, two Bell pairs have rank four. The
single-edge input mixture admits a decomposition bounded by rank two. -/
theorem two_bell_edges_cannot_be_strictly_heralded
    (catalystNumber : Nat) (hcatalyst : 0 < catalystNumber) :
    ¬ (4 * catalystNumber ≤ 2 * catalystNumber) := by
  intro h
  have impossible := heralded_rank_le_of_strict_return 2 4 catalystNumber hcatalyst h
  exact (by decide : ¬ (4 : Nat) ≤ 2) impossible

/-- After exact repeated return, an output pure on a selected cut would
have exponentially growing Schmidt rank. A comparator input separable on
that cut gives a fixed bound from the finite-dimensional catalyst. -/
theorem no_pure_output_with_fixed_rank_bound
    (outputRank bound : Nat) (hout : 2 ≤ outputRank)
    (hbound : ∀ rounds, outputRank ^ rounds ≤ bound) : False := by
  have hgrow : ∀ rounds, rounds + 1 ≤ outputRank ^ rounds := by
    intro rounds
    induction rounds with
    | zero => simp
    | succ rounds ih =>
      rw [Nat.pow_succ]
      have h := Nat.mul_le_mul ih hout
      omega
  have h := Nat.le_trans (hgrow bound) (hbound bound)
  omega

end QuantumCatalysis
