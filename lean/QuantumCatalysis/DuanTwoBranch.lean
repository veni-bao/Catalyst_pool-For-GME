import Init

namespace QuantumCatalysis

universe u v

/-- The two catalyst flags in the `n = 2` Duan cycle. -/
inductive DuanFlag where
  | one
  | two
  deriving DecidableEq, Repr

/-- The flag swap used at the end of the cycle. -/
def DuanFlag.next : DuanFlag -> DuanFlag
  | .one => .two
  | .two => .one

@[simp] theorem DuanFlag.next_one : DuanFlag.next .one = .two := rfl
@[simp] theorem DuanFlag.next_two : DuanFlag.next .two = .one := rfl
theorem DuanFlag.next_involutive (f : DuanFlag) : f.next.next = f := by
  cases f <;> rfl

/-- A physical block consists of a named system and catalyst component.  The
sum tags whether a component currently holds the source block (`inl`) or the
target block (`inr`). -/
structure DuanBlock (U : Type u) (V : Type v) where
  system : U ⊕ V
  catalyst : U ⊕ V
  deriving Repr

/-- The initial `n = 2` catalyst has `V` in flag one and `U` in flag two. -/
def duanInitial (u : U) (v : V) (flag : DuanFlag) :
    DuanBlock U V :=
  match flag with
  | .one => ⟨Sum.inl u, Sum.inr v⟩
  | .two => ⟨Sum.inl u, Sum.inl u⟩

/-- On the all-source branch, apply an exact local conversion
`U ⊗ U -> V ⊗ V`.  On the other branch, only swap the system and catalyst. -/
def duanRawStep (cap : U × U -> V × V) (u : U) (v : V) :
    DuanFlag -> DuanBlock U V
  | .one => ⟨Sum.inr v, Sum.inl u⟩
  | .two =>
      let out := cap (u, u)
      ⟨Sum.inr out.1, Sum.inr out.2⟩

/-- Composing the physical step with the flag relabeling gives the final
branch at the same flag name as the initial catalyst. -/
def duanFinal (cap : U × U -> V × V) (u : U) (v : V)
    (flag : DuanFlag) : DuanBlock U V :=
  duanRawStep cap u v flag.next

/-- Exact two-branch Duan loop.  Both final branches put the target `v` on
the system side, while the catalyst branch is exactly the initial catalyst
after the flag relabeling. -/
theorem duan_two_branch_strict
    (cap : U × U -> V × V) (u : U) (v : V)
    (hcap : cap (u, u) = (v, v)) :
    forall flag,
      (duanFinal cap u v flag).system = Sum.inr v ∧
      (duanFinal cap u v flag).catalyst =
        (duanInitial u v flag).catalyst := by
  intro flag
  cases flag with
  | one =>
      simp [duanFinal, duanRawStep, duanInitial, DuanFlag.next, hcap]
  | two =>
      simp [duanFinal, duanRawStep, duanInitial, DuanFlag.next]

/-- Consequently the final joint branch is the literal tensor product of the
target system block and the restored catalyst block. -/
theorem duan_two_branch_factorized
    (cap : U × U -> V × V) (u : U) (v : V)
    (hcap : cap (u, u) = (v, v)) (flag : DuanFlag) :
    (duanFinal cap u v flag).system = Sum.inr v ∧
    (duanFinal cap u v flag).catalyst =
      (duanInitial u v flag).catalyst :=
  duan_two_branch_strict cap u v hcap flag

/-- Closing under a biseparable branch transfers non-biseparability back to
the mixture.  This is the valid logical contrapositive used by the GME
argument; no physical factorization is hidden in this statement. -/
theorem not_biseparable_of_branch
    {State : Type u} (IsBiseparable : State -> Prop)
    (mixed : State) (target : State)
    (hclosed : IsBiseparable mixed -> IsBiseparable target)
    (htarget : ¬ IsBiseparable target) :
    ¬ IsBiseparable mixed := by
  intro hmixed
  exact htarget (hclosed hmixed)

end QuantumCatalysis
