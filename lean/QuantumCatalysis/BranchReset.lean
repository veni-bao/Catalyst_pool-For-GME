import Init

namespace QuantumCatalysis

universe u v w

/-- Branch data with weights and tagged system and catalyst components.
`p i` is the branch weight, `A i` the target branch, and `C i` the catalyst
branch.  Orthogonal flag labels are implicit in `i`. -/
structure BranchedState (I : Type u) (A : Type v) (C : Type w) where
  p : I -> Rat
  A : I -> A
  C : I -> C

/-- A state is product across the system/catalyst cut when every branch has
the same catalyst component. -/
def ProductAcross {I : Type u} {A : Type v} {C : Type w}
    (s : BranchedState I A C) (_omega : C) : Prop :=
  forall i, s.C i = _omega

/-- Branch-dependent local corrections on the catalyst, followed by forgetting
the correction labels, restore a common catalyst component. -/
def localReset {I : Type u} {A : Type v} {C : Type w}
    (s : BranchedState I A C) (undo : I -> C -> C) :
    BranchedState I A C :=
  { p := s.p, A := s.A, C := fun i => undo i (s.C i) }

/-- Exact branch-reset lemma.  If every branch is `U_i ω`, then applying the
local inverse `U_i⁻¹` gives the literal tensor-product normal form
`(sum_i p_i A_i) tensor ω`. -/
theorem branch_reset_exact
    {I : Type u} {A : Type v} {C : Type w}
    (s : BranchedState I A C) (U Uinv : I -> C -> C) (omega : C)
    (hpre : forall i, s.C i = U i omega)
    (hinv : forall i c, Uinv i (U i c) = c) :
    ProductAcross (localReset s Uinv) omega := by
  intro i
  dsimp [localReset]
  rw [hpre i]
  exact hinv i omega

-- The branch identity places no reachability claim on the input branches.

end QuantumCatalysis
