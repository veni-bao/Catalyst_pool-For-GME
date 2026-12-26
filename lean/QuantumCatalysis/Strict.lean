import Init

namespace QuantumCatalysis

universe u

/-- Data needed for the reversed-relative-entropy no-go argument.

`R` is a real-valued resource measure on the restricted class of states
where it is finite.  The structure deliberately records the physical
properties used by the proof instead of hiding them in an opaque import. -/
structure ReversedResourceMeasure (State : Type u) where
  R : State -> Rat
  nonneg : forall x, 0 <= R x

/-- Additive and monotone resource measures cancel from both sides of a
strict catalytic equation.  Consequently a zero-resource input cannot be
converted into a positive-resource output. -/
theorem strict_catalysis_preserves_zero_resource
    {State : Type u}
    (M : ReversedResourceMeasure State)
    (tensor : State -> State -> State)
    (step : State -> State)
    (rho omega sigma : State)
    (hadd : forall x y, M.R (tensor x y) = M.R x + M.R y)
    (hmono : M.R (step (tensor rho omega)) <= M.R (tensor rho omega))
    (hstrict : step (tensor rho omega) = tensor sigma omega)
    (hrho : M.R rho = 0) :
    M.R sigma = 0 := by
  have hout : M.R (tensor sigma omega) <= M.R (tensor rho omega) := by
    simpa [hstrict] using hmono
  rw [hadd, hadd] at hout
  rw [hrho] at hout
  have hs : M.R sigma <= 0 := by
    exact (Rat.add_le_add_right (a := M.R sigma) (b := 0) (c := M.R omega)).mp (by
      simpa using hout)
  exact Rat.le_antisymm hs (M.nonneg sigma)

/-- If the output has positive resource, strict conversion from a
zero-resource input is impossible. -/
theorem not_strict_activation
    {State : Type u}
    (M : ReversedResourceMeasure State)
    (tensor : State -> State -> State)
    (step : State -> State)
    (rho omega sigma : State)
    (hadd : forall x y, M.R (tensor x y) = M.R x + M.R y)
    (hmono : M.R (step (tensor rho omega)) <= M.R (tensor rho omega))
    (hstrict : step (tensor rho omega) = tensor sigma omega)
    (hrho : M.R rho = 0)
    (hsigma : 0 < M.R sigma) :
    False := by
  have hzero := strict_catalysis_preserves_zero_resource
    M tensor step rho omega sigma hadd hmono hstrict hrho
  exact (Rat.ne_of_gt hsigma) hzero

end QuantumCatalysis
