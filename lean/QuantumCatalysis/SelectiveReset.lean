import Lean

namespace QuantumCatalysis.Selective
open Lean.Grind

/- The four columns are success, a common blank, retained X and retained Y.
Their deviations are measured against the product of their marginals.
i is the final level and x,y are the unconditional discarded masses there. -/
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Using doubled probabilities, once all unused X pairs have been discarded, the common blank is
independent and retained Y has precisely the opposite deviation to success. -/
theorem discard_X_only (pi g s p : R) :
    s + (pi - s) = pi ∧
    (pi - g) - (1-p)*pi = -(g-p*pi) := by
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- A fixed fraction of leftover X is merged with the blank. The two
other deviations are unchanged. All masses in this lemma are doubled. -/
theorem thinning (pi flow a t : R) :
    flow + t*(pi-flow) - (a+t*(1-a))*pi = (1-t)*(flow-a*pi) ∧
    (1-t)*(pi-flow) - (1-t)*(1-a)*pi = -(1-t)*(flow-a*pi) := by
  grind

/-- Per-level dual inequality using ordinary probability masses.
u and v are twice the success and incoming storage probabilities at this
level. a is 2p, b is 2(p+r), z=a/b. -/
theorem witness (pi u v x y rx ry a b z g s X Y : R)
    (hpi : 0 ≤ pi) (hx : 0 ≤ x) (hry : 0 ≤ ry) (hz : 0 ≤ z)
    (hscale : z*b = a) (hcost : b = a + 2*(rx+ry))
    (hg : 2*g = u - a*pi) (hs : 2*s = v + 2*(x+y) - b*pi)
    (hX : 2*X = pi-v-2*x - (1-a-2*rx)*pi)
    (hY : 2*Y = pi-u-2*y - (1-a-2*ry)*pi) :
    z*v-u ≤ -g+s+(1-2*z)*X+Y := by
  have h1 := OrderedRing.mul_nonneg hry hpi
  have h2 := OrderedRing.mul_nonneg hz (show 0 ≤ x+ry*pi by grind)
  have hcostpi := congrArg (fun t : R => t*pi) hcost
  have hscalePi := congrArg (fun t : R => t*pi) hscale
  have hscaledCost := congrArg (fun t : R => z*(t*pi)) hcost
  have hscaledX := congrArg (fun t : R => z*t) hX
  clear hcost hscale
  have he : g+s+X+Y = 0 := by
    clear hscaledCost hscaledX hscalePi
    grind
  clear hX hY hs hcostpi
  have hproof : -g+s+(1-2*z)*X+Y = z*v-u + 2*z*(x+ry*pi) := by
    grind
  rw [hproof]
  grind

/-- Each of the four test coefficients is in [-1,1]. -/
theorem coefficient (z : R) (hl : 0 ≤ z) (hu : z ≤ 1) :
    -1 ≤ 1-2*z ∧ 1-2*z ≤ 1 := by grind

/-- For a centered column, summing this bound with 0<=w<=1 gives at
most the column's positive mass. -/
theorem test_point (w delta pos : R) (hl : 0 ≤ w) (hu : w ≤ 1)
    (hp : 0 ≤ pos) (hd : delta ≤ pos) : w*delta ≤ pos := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hd hl
  have h' := OrderedRing.mul_le_mul_of_nonneg_right hu hp
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
def sumN (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sumN f n + f n

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- If z*w(i+1)-w(i)=c, the sum over edges evaluates to c times
the total doubled success flow. -/
theorem telescope (z c : R) (w x : Nat → R) (m : Nat)
    (hrec : ∀ i, i < m → z*w (i+1)-w i = c) :
    sumN (fun i => w (i+1)*(z*x i) - w i*x i) m = c * sumN x m := by
  induction m with
  | zero => rw [sumN,sumN]; grind
  | succ n ih =>
    have h := hrec n (by omega)
    have h' := ih (fun i hi => hrec i (by omega))
    rw [sumN,sumN,h']
    grind

end QuantumCatalysis.Selective
