import Lean

namespace QuantumCatalysis.Pool
open Lean.Grind

/- This part works over ordered commutative rings. For a success operation L,
p j = Tr(L^j omega). A test with j future successes bounds the difference
p j - b * p (j+1), where b is the reciprocal of the success rate under
the chosen input. The operator-to-scalar step is in the research note. -/
section Tests
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem finite_success_bound (p : Nat → R) (b d : R) (hb : 1 ≤ b)
    (htest : ∀ j, 1 ≤ j → p j - b * p (j+1) ≤ 2*d)
    (m i : Nat) (hi : 1 ≤ i) (hstop : p (i+m) = 0) :
    (b-1)*p i ≤ (b^m-1)*(2*d) := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hstop
    rw [hstop, Semiring.pow_zero]
    grind
  | succ m ih =>
    have hs : p (i+1+m) = 0 := by
      rw [show i+1+m = i+(m+1) by omega]
      exact hstop
    have ha := OrderedRing.mul_le_mul_of_nonneg_left
      (ih (i+1) (by omega) hs) (show 0 ≤ b by grind)
    have hc := OrderedRing.mul_le_mul_of_nonneg_left
      (htest i hi) (show 0 ≤ b-1 by grind)
    have h := OrderedAdd.add_le_add ha hc
    rw [Semiring.pow_succ]
    grind

theorem one_edge_lower (p : Nat → R) (d : R) (M : Nat)
    (hfirst : 2 * p 1 = 1) (hstop : p (M+1) = 0)
    (htest : ∀ j, 1 ≤ j → p j - 2 * p (j+1) ≤ 2*d) :
    1 ≤ 4 * (2^M-1) * d := by
  rw [Nat.add_comm] at hstop
  have h := finite_success_bound p 2 d (by grind) htest M 1 (by decide) hstop
  grind

theorem general_pool_lower (p : Nat → R) (d : R) (M : Nat)
    (hfirst : 4 * p 1 = 1) (hstop : p (M+1) = 0)
    (htest : ∀ j, 1 ≤ j → p j - 4 * p (j+1) ≤ 2*d) :
    3 ≤ 8 * (4^M-1) * d := by
  rw [Nat.add_comm] at hstop
  have h := finite_success_bound p 4 d (by grind) htest M 1 (by decide) hstop
  grind

end Tests
/- Integer weights. Capacity M=m+1 is positive. Each edge carries an equal
flow in either direction, with f(k) the flow between k and k+1. -/
def flux (m k : Nat) := if k ≤ m then 2^(m-k) else 0
def below (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k
def mass (m : Nat) : Nat → Nat
  | 0 => 2*(2^(m+1)-1)
  | k+1 => 2*flux m k

def total (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => total (fun j => f (j+1)) n + f 0

theorem flux_total (m : Nat) : total (flux m) m = 2^(m+1)-1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have shift : (fun j => flux (m+1) (j+1)) = flux m := by
      funext j
      simp [flux]
    rw [total, shift, ih]
    have hp := Nat.two_pow_pos (m+1)
    simp only [flux, Nat.zero_le, ite_true, Nat.sub_zero]
    rw [Nat.pow_succ 2 (m+1)]
    omega

theorem total_twice (f : Nat → Nat) (m : Nat) :
    total (fun k => 2*f k) m = 2 * total f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [total, total, ih (fun k => f (k+1))]
    omega

theorem geometric_normalization (m : Nat) :
    total (mass m) (m+1) = 4*(2^(m+1)-1) ∧
    total (mass m) (m+1) = 4 * total (flux m) m := by
  rw [total, show (fun j => mass m (j+1)) = (fun j => 2*flux m j) by rfl,
    total_twice, flux_total, mass]
  omega

theorem geometric_edges (m k : Nat) (hk : k ≤ m+1) :
    mass m k = 2 * below (flux m) k + (if k = 0 then 2*(2^(m+1)-1) else 0) ∧
    4 * flux m k + (if k = m+1 then 2 else 0) =
      mass m k + (if k = 0 then 2 else 0) := by
  cases k with
  | zero =>
    have hp := Nat.two_pow_pos (m+1)
    simp [below, mass, flux, Nat.pow_succ]
    omega
  | succ k =>
    have hkm : k ≤ m := by omega
    by_cases h : k = m
    · subst k
      simp [mass, below, flux, show ¬ m+1 ≤ m by omega]
    · have hlt : k+1 ≤ m := by omega
      have he : m-k = m-(k+1)+1 := by omega
      simp only [mass, below, flux, ite_eq_left hkm, ite_eq_left hlt, he, Nat.pow_succ]
      split <;> split <;> omega

/-- Check that each input type is used at most half the time at each level,
and the incoming mass is exactly the starting mass, including self-loops. -/
theorem stationary (w up down : Nat) (hu : 2 * up ≤ w) (hd : 2 * down ≤ w) :
    (w - up - down) + down + up = w := by omega

theorem geometric_protocol (m k : Nat) (hk : k ≤ m+1) :
    let w := mass m k
    let up := flux m k
    let down := below (flux m) k
    2*up ≤ w ∧ 2*down ≤ w ∧ (w-up-down)+down+up = w := by
  have h := geometric_edges m k hk
  have hw : 2 ≤ mass m k := by
    cases k with
    | zero =>
      have hp := Nat.two_pow_pos m
      rw [mass, Nat.pow_succ]
      omega
    | succ k =>
      have hp := Nat.two_pow_pos (m-k)
      rw [mass, flux, ite_eq_left (show k ≤ m by omega)]
      omega
  have he : (if k = 0 then 2 else 0) ≤ 2 := by split <;> omega
  dsimp
  exact ⟨by omega, by omega, stationary _ _ _ (by omega) (by omega)⟩

/-- The success block has weights flux m k divided by the normalization N.
Multiplying the absolute deviation from independence by 4N, only two
endpoints contribute, independently of capacity. -/
def gap (m k : Nat) :=
  let x := 4 * flux m k
  let y := mass m k
  (x-y) + (y-x)

theorem geometric_gap (m k : Nat) (hk : k ≤ m+1) :
    gap m k = if k = 0 ∨ k = m+1 then 2 else 0 := by
  have h := (geometric_edges m k hk).2
  unfold gap
  dsimp
  split <;> split at h <;> split at h <;> omega

theorem total_end (m : Nat) (g : Nat → Nat)
    (h : ∀ k, k ≤ m → g k = if k = m then 2 else 0) :
    total g m = 2 := by
  induction m generalizing g with
  | zero => exact h 0 (by decide)
  | succ m ih =>
    rw [total, h 0 (by omega)]
    have he := ih (fun k => g (k+1)) (by
      intro k hk
      simp [h (k+1) (by omega)])
    simp [he]

theorem geometric_error_numerator (m : Nat) : total (gap m) (m+1) = 4 := by
  have he := total_end m (fun k => gap m (k+1)) (by
    intro k hk
    simp [geometric_gap m (k+1) (by omega)])
  rw [total, he, geometric_gap m 0 (by omega)]
  simp

/- Four output flags, in units of 1/(4M). At each level, counts 'up' and
'down' also give the incoming success and empty counts, respectively.
Each incoming edge has weight one. Single-edge outputs stay in place. -/
def flatEdge (M k : Nat) := if k < M then 1 else 0
def flatMass (M k : Nat) := 2 * (flatEdge M k + below (flatEdge M) k)

theorem flat_protocol (M k : Nat) (hM : 0 < M) (hk : k ≤ M) :
    let u := flatEdge M k
    let v := below (flatEdge M) k
    let w := flatMass M k
    -- Outgoing: S=v, empty=u, X=u, Y=v. Incoming: S=u, empty=v, X=u, Y=v.
    v+u+u+v = w ∧ u+v+u+v = w ∧
      (if k = 0 ∨ k = M then w = 2 else w = 4) ∧
      (if k = 0 ∨ k = M then u+v = 1 else u = 1 ∧ v = 1) := by
  cases k with
  | zero => simp [flatEdge, below, flatMass, hM]
  | succ k =>
    have he : k < M := by omega
    by_cases h : k+1 = M
    · subst M
      simp [flatMass, below, flatEdge, he]
    · simp [flatMass, below, flatEdge, h, he, show k+1 < M by omega]

/-- A string of t exact pure two-edge successes has rank 4^t across B.
The supply of t single edges and the initial pool has Schmidt number
at most 2^t * 2^M on that cut. -/
theorem run_length_cap (M t : Nat) (hrank : 4^t ≤ 2^t * 2^M) : t ≤ M := by
  rw [show 4 = 2 * 2 by decide, Nat.mul_pow] at hrank
  have hp := Nat.le_of_mul_le_mul_left hrank (Nat.two_pow_pos t)
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h) hp)

theorem no_long_run (M : Nat) : ¬ (4^(M+1) ≤ 2^(M+1) * 2^M) := by
  intro h
  have ht := run_length_cap M (M+1) h
  omega

/-- Half-step walks in the full-output protocol. The first bit of the
reversed pair is fixed by the input type. Intermediate points are odd. -/
inductive Flag where
  | both
  | empty
  | onlyX
  | onlyY
  deriving DecidableEq, Repr

def reversePair : Flag → Int × Int
  | .both => (1,1)
  | .empty => (-1,-1)
  | .onlyX => (1,-1)
  | .onlyY => (-1,1)

def allowed (M k : Nat) : Flag → Prop
  | .both | .onlyX => k < M
  | .empty | .onlyY => 0 < k

theorem reverse_walk_test (M k : Nat) (hk : k ≤ M) (f : Flag) :
    let x := 2 * (k : Int) + (reversePair f).1
    let y := x + (reversePair f).2
    allowed M k f ↔ (0 ≤ x ∧ x ≤ 2 * (M : Int) ∧ 0 ≤ y ∧ y ≤ 2 * (M : Int)) := by
  cases f <;> simp [allowed, reversePair] <;> omega

/-- Check the capacity at a million rounds for the linear upper bound,
using integer arithmetic with error threshold 10^(-10). -/
theorem capacity_certificate :
    4*((2:Nat)^51-1) < 10^6*10^10 ∧
    10^6*10^10 ≤ 4*((2:Nat)^52-1) ∧
    10^6*10^10 ≤ (2:Nat)^(53+1) := by decide +kernel

section Hybrid
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Contractivity and triangle inequality give the input hypothesis.
This concerns the whole output history AND the final pool. -/
theorem hybrid_bound (err : Nat → R) (d : R) (hinit : err 0 = 0)
    (hstep : ∀ n, err (n+1) ≤ err n + d) (T : Nat) :
    err T ≤ (T : R) * d := by
  induction T with
  | zero => rw [hinit, Semiring.natCast_zero]; grind
  | succ T ih =>
    rw [Semiring.natCast_succ]
    have h := hstep T
    grind

/-- Stationary squared-maximum identity for the four-flag lower bound.
Here a = E[Z Y_next], v = E[Z^2] = 1/2 and M*d bounds the centered test.
The probabilistic construction of Y is separate. -/
theorem full_general_witness (a v cap d : R)
    (hstationary : 2*a + v = 0) (hvariance : 2*v = 1)
    (htest : -a ≤ cap*d) :
    1 ≤ 4*cap*d := by grind

/-- If the A cut of the pool is separable, the output identifies the fresh
input X. Then E[X Y]=0 and E[X Z]=1/2, a stronger witness. -/
theorem full_one_edge_witness (before after cross cap d : R)
    (hfresh : before = 0) (hbalance : before = cross + after)
    (hcross : 2*cross = 1) (htest : -after ≤ cap*d) :
    1 ≤ 2*cap*d := by grind

end Hybrid

end QuantumCatalysis.Pool
