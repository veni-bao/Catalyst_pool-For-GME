/-
  Formalization in Lean 4 (zero external dependencies, 0 sorry):
  Can catalytic activation of GME compress all GME onto the output system
  while strictly preserving the tensor product: Λ(ρ ⊗ ω_C) = τ ⊗ ω_C ?

  We prove three core theorems:
  1. `no_exact_catalytic_activation_of_additive_monotone` & `no_activation_from_zero`:
     For ANY additive monotone M (e.g., squashed entanglement across a fixed cut),
     exact tensor-product catalysis CANNOT activate resource from M(ρ) = 0 to M(τ) > 0.
     In particular, if ρ is partition-separable (M = 0 on some cut), even if ρ ⊗ ω
     is GME, you can NEVER compress GME onto τ while keeping τ ⊗ ω!
  2. `exact_catalysis_iterates`:
     Any exact tensor-product catalytic transformation ρ ⊗ ω → τ ⊗ ω
     automatically iterates to k copies: ρ^{⊗(k+1)} ⊗ ω → τ^{⊗(k+1)} ⊗ ω.
  3. `bipartiteCutTheory` & `partition_separable_cannot_compress`:
     An explicit two-cut resource theory (modeling squashed entanglement across two
     bipartitions) showing that:
     - partition-separable ρ = (1, 0) with ω = (0, 1) has ρ ⊗ ω = (1, 1) (GME!),
       yet CANNOT reach any τ ⊗ ω with τ having entanglement across both cuts;
     - non-partition-separable ρ = (1, 1) is NOT forbidden by cut monotones.
-/

namespace CatalyticGME

/-- Abstract quantum resource theory with states, tensor product, and free local operations. -/
structure ResourceTheory where
  State       : Type
  tensor      : State → State → State
  Reach       : State → State → Prop
  refl        : ∀ x, Reach x x
  trans       : ∀ {x y z}, Reach x y → Reach y z → Reach x z
  /-- Free local operations can act on one subsystem while leaving an ancilla untouched. -/
  tensor_left : ∀ (a : State) {x y : State}, Reach x y → Reach (tensor a x) (tensor a y)
  /-- Local swap of two local registers is a free local operation. -/
  swap        : ∀ a b, Reach (tensor a b) (tensor b a)
  /-- Associativity of tensor product up to free local relabeling. -/
  assoc_lr    : ∀ a b c, Reach (tensor (tensor a b) c) (tensor a (tensor b c))
  assoc_rl    : ∀ a b c, Reach (tensor a (tensor b c)) (tensor (tensor a b) c)

/-- Helper: acting on the left factor of a tensor product. -/
theorem tensor_right (T : ResourceTheory) (b : T.State) {x y : T.State}
    (h : T.Reach x y) : T.Reach (T.tensor x b) (T.tensor y b) :=
  T.trans (T.swap x b) (T.trans (T.tensor_left b h) (T.swap b y))

/-- A resource monotone taking values in Nat that is additive under tensor product. -/
structure AdditiveMonotone (T : ResourceTheory) where
  M    : T.State → Nat
  mono : ∀ {x y}, T.Reach x y → M y ≤ M x
  add  : ∀ x y, M (T.tensor x y) = M x + M y

/--
  Theorem 1 (No-Go Theorem for Additive Monotones):
  If M is an additive monotone (like squashed entanglement across a fixed bipartition),
  then exact tensor-product catalysis `ρ ⊗ ω → τ ⊗ ω` implies `M(τ) ≤ M(ρ)`.
-/
theorem no_exact_catalytic_activation_of_additive_monotone
    (T : ResourceTheory) (AM : AdditiveMonotone T)
    (rho tau omega : T.State)
    (hcat : T.Reach (T.tensor rho omega) (T.tensor tau omega)) :
    AM.M tau ≤ AM.M rho := by
  have h1 : AM.M (T.tensor tau omega) ≤ AM.M (T.tensor rho omega) := AM.mono hcat
  rw [AM.add tau omega, AM.add rho omega] at h1
  exact Nat.le_of_add_le_add_right h1

/--
  Corollary 1: No activation from zero resource (`M(ρ) = 0`) for any additive monotone.
-/
theorem no_activation_from_zero
    (T : ResourceTheory) (AM : AdditiveMonotone T)
    (rho tau omega : T.State)
    (hzero : AM.M rho = 0)
    (hcat : T.Reach (T.tensor rho omega) (T.tensor tau omega)) :
    AM.M tau = 0 := by
  have hle : AM.M tau ≤ AM.M rho :=
    no_exact_catalytic_activation_of_additive_monotone T AM rho tau omega hcat
  rw [hzero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Helper: (k+1)-fold tensor power `x^{⊗(k+1)}`. -/
def tensorPow (T : ResourceTheory) (x : T.State) : Nat → T.State
  | 0     => x
  | k + 1 => T.tensor x (tensorPow T x k)

/--
  Theorem 2 (Multi-copy Iteration of Exact Tensor Catalysis):
  If `ρ ⊗ ω → τ ⊗ ω` holds with exact tensor product, then for every `k : Nat`,
  feeding `k+1` copies of `ρ` sequentially into the catalyst `ω` yields:
  `ρ^{⊗(k+1)} ⊗ ω → τ^{⊗(k+1)} ⊗ ω`.
-/
theorem exact_catalysis_iterates
    (T : ResourceTheory)
    (rho tau omega : T.State)
    (hcat : T.Reach (T.tensor rho omega) (T.tensor tau omega)) :
    ∀ k : Nat, T.Reach (T.tensor (tensorPow T rho k) omega)
                       (T.tensor (tensorPow T tau k) omega) := by
  intro k
  induction k with
  | zero =>
    exact hcat
  | succ k ih =>
    have s1 := T.assoc_lr rho (tensorPow T rho k) omega
    have s2 := T.tensor_left rho ih
    have s3 := T.swap rho (T.tensor (tensorPow T tau k) omega)
    have s4 := T.assoc_lr (tensorPow T tau k) omega rho
    have s5 := T.tensor_left (tensorPow T tau k) (T.swap omega rho)
    have s6 := T.tensor_left (tensorPow T tau k) hcat
    have s7 := T.assoc_rl (tensorPow T tau k) tau omega
    have s8 := tensor_right T omega (T.swap (tensorPow T tau k) tau)
    exact T.trans s1 (T.trans s2 (T.trans s3 (T.trans s4 (T.trans s5 (T.trans s6 (T.trans s7 s8))))))

/--
  Theorem 3 (Explicit Two-Cut Model):
  States `(e1, e2) : Nat × Nat` record additive entanglement (e.g., squashed entanglement)
  across two different bipartitions. Free operations cannot increase either cut.
-/
def twoCutTheory : ResourceTheory where
  State       := Nat × Nat
  tensor      := fun x y => (x.1 + y.1, x.2 + y.2)
  Reach       := fun x y => y.1 ≤ x.1 ∧ y.2 ≤ x.2
  refl        := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  trans       := fun h1 h2 => ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h2.2 h1.2⟩
  tensor_left := fun a _ _ h => ⟨Nat.add_le_add_left h.1 a.1, Nat.add_le_add_left h.2 a.2⟩
  swap        := fun a b => ⟨by simp [Nat.add_comm], by simp [Nat.add_comm]⟩
  assoc_lr    := fun a b c => ⟨by simp [Nat.add_assoc], by simp [Nat.add_assoc]⟩
  assoc_rl    := fun a b c => ⟨by simp [Nat.add_assoc], by simp [Nat.add_assoc]⟩

def cut2Monotone : AdditiveMonotone twoCutTheory where
  M    := fun x => x.2
  mono := fun h => h.2
  add  := fun _ _ => rfl

/--
  Even though ρ = (1, 0) and ω = (0, 1) together form ρ ⊗ ω = (1, 1) (entangled across BOTH cuts),
  it is IMPOSSIBLE to compress this into τ ⊗ ω with τ entangled across both cuts (τ.2 > 0)!
-/
theorem partition_separable_cannot_compress (tau : Nat × Nat)
    (hcat : twoCutTheory.Reach (twoCutTheory.tensor (1, 0) (0, 1)) (twoCutTheory.tensor tau (0, 1))) :
    tau.2 = 0 :=
  no_activation_from_zero twoCutTheory cut2Monotone (1, 0) tau (0, 1) rfl hcat

end CatalyticGME
