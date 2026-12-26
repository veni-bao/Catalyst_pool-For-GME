import Lean

/- Stationary XY inventory. Reverse the indexing: v 0 is the probability of a
full reservoir, v M the probability of an empty reservoir. a = twice the
success probability. b j is the positive part of a*v j minus the outgoing
upward flow in units of twice its stationary mass. The derivation of this
model and the full-output optimization are in the accompanying note. -/
namespace QuantumCatalysis.Frontier
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def total (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total f n + f n

theorem powers (a : R) (ha : 0 < a) (hu : a ≤ 1) (j : Nat) :
    0 < a^j ∧ a^j ≤ 1 := by
  induction j with
  | zero => rw [Semiring.pow_zero]; grind
  | succ j ih =>
    rw [Semiring.pow_succ]
    have h := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ a^j by grind)
    exact ⟨OrderedRing.mul_pos ih.1 ha, by grind⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sum_step (b : Nat → R) (n : Nat) :
    total b (n+1) = total b n + b n := rfl

theorem prefix_le (b : Nat → R) (m n : Nat) (hm : m ≤ n)
    (hb : ∀ i, i < n → 0 ≤ b i) : total b m ≤ total b n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    grind
  | succ n ih =>
    by_cases h : m = n+1
    · subst m; grind
    have t := ih (by omega) (fun i hi => hb i (by omega))
    have u := hb n (by omega)
    rw [sum_step b n]
    grind

/-- A cut just before and after a given level bounds its equilibrium mass.
Left and right are sums of paired edge flows, measured in units of 2f. -/
theorem level_cap (a v left right before after : R)
    (h1 : left ≤ before) (h2 : right ≤ after)
    (hs : left + right = a) (hn : before + v + after = 1) :
    v ≤ 1-a := by grind

/-- Starting from the full endpoint, propagate the unavoidable shortfall
backwards along a path, for any capacity and any nonnegative deficits. -/
theorem tail_test (a : R) (v b : Nat → R) (M : Nat)
    (ha : 0 < a) (hu : a ≤ 1)
    (hb : ∀ j, j ≤ M → 0 ≤ b j)
    (hend : a*v 0 ≤ b 0)
    (hstep : ∀ j, j < M → a*v (j+1) ≤ v j + b (j+1))
    (j : Nat) (hj : j ≤ M) :
    a^(j+1)*v j ≤ total b (M+1) := by
  have ht : a^(j+1)*v j ≤ total b (j+1) := by
    induction j with
    | zero =>
      rw [Semiring.pow_succ, Semiring.pow_zero, total, total]
      grind
    | succ j ih =>
      have hi := ih (by omega)
      have hp := powers a ha hu (j+1)
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left (hstep j (by omega))
        (show 0 ≤ a^(j+1) by grind)
      have h2 := OrderedRing.mul_le_mul_of_nonneg_right hp.2 (hb (j+1) hj)
      rw [Semiring.pow_succ a (j+1), sum_step b (j+1)]
      grind
  have he := prefix_le b (j+1) (M+1) (by omega) (fun i h => hb i (by omega))
  grind

/-- If w is the normalized clipped-geometric envelope at d, no admissible
competitor can have total binary deficit smaller than d. At the full end
the geometric constraint is tight even at the uniform limiting rate. -/
theorem binary_frontier (a d : R) (v w b : Nat → R) (M : Nat)
    (ha : 0 < a) (hu : a ≤ 1)
    (hb : ∀ j, j ≤ M → 0 ≤ b j)
    (hend : a*v 0 ≤ b 0)
    (hstep : ∀ j, j < M → a*v (j+1) ≤ v j + b (j+1))
    (hcap : ∀ j, j ≤ M → v j ≤ 1-a)
    (henv : ∀ j, j ≤ M → w j = 1-a ∨ a^(j+1)*w j = d)
    (htight : a*w 0 = d)
    (hv : total v (M+1) = 1) (hw : total w (M+1) = 1) :
    d ≤ total b (M+1) := by
  by_cases h : d ≤ total b (M+1)
  · exact h
  have hle : ∀ j, j ≤ M → v j ≤ w j := by
    intro j hj
    rcases henv j hj with hs | hs
    · rw [hs]; exact hcap j hj
    · have hc := tail_test a v b M ha hu hb hend hstep j hj
      have hp := (powers a ha hu (j+1)).1
      by_cases he : v j ≤ w j
      · exact he
      have hh := OrderedRing.mul_lt_mul_of_pos_left (show w j < v j by grind) hp
      grind
  have ht := tail_test a v b M ha hu hb hend hstep 0 (by omega)
  rw [Semiring.pow_succ, Semiring.pow_zero] at ht
  have hlt : v 0 < w 0 := by
    by_cases he : v 0 < w 0
    · exact he
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (show w 0 ≤ v 0 by grind)
      (show 0 ≤ a by grind)
    grind
  have hs : ∀ n, n ≤ M → total v (n+1) < total w (n+1) := by
    intro n hn
    induction n with
    | zero => rw [total, total, total, total]; grind
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hle (n+1) hn
      rw [sum_step v (n+1), sum_step w (n+1)]
      grind
  have hc := hs M (by omega)
  grind

/-- The clipped envelope is feasible with deterministic withdrawal and
no interior positive deficits. u and v are consecutive probabilities,
starting from the full end. s is a positive power of a. -/
theorem feasible_edge (a s d u v : R) (ha : 0 < a) (hu : a ≤ 1)
    (hs : 0 < s) (hn : 0 ≤ u) (h0 : u ≤ 1-a) (h1 : v ≤ 1-a)
    (e0 : s*u ≤ d) (e1 : s*a*v ≤ d)
    (t0 : u = 1-a ∨ s*u = d) (t1 : v = 1-a ∨ s*a*v = d) :
    a*v ≤ u ∧ u ≤ v := by
  have hsa := OrderedRing.mul_pos hs ha
  constructor
  · rcases t0 with t | t
    · have h := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ a by grind)
      have h' := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ 1-a by grind)
      grind
    · by_cases h : a*v ≤ u
      · exact h
      have hc := OrderedRing.mul_lt_mul_of_pos_left (show u < a*v by grind) hs
      grind
  · rcases t1 with t | t
    · grind
    · have h := OrderedRing.mul_le_mul_of_nonneg_right hu hn
      have h' := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ s by grind)
      by_cases hle : u ≤ v
      · exact hle
      have hc := OrderedRing.mul_lt_mul_of_pos_left (show v < u by grind) hsa
      grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- With the empty probability equal to 1-a, the total accepted X input
mass is a. Only the full end contributes to the positive deficit. -/
theorem achieved (a d : R) (w b : Nat → R) (M : Nat)
    (hn : total w (M+1) = 1) (he : w M = 1-a)
    (ht : b 0 = d) (hi : ∀ j, j < M → b (j+1) = 0) :
    total w M = a ∧ total b (M+1) = d := by
  rw [sum_step] at hn
  constructor
  · grind
  · have h : ∀ j, j ≤ M → total b (j+1) = d := by
      intro j hj
      induction j with
      | zero => rw [total, total]; grind
      | succ j ih =>
        rw [sum_step b (j+1), ih (by omega), hi j (by omega)]
        grind
    exact h M (by omega)

end QuantumCatalysis.Frontier
