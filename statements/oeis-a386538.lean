import Mathlib

/-!
# Huber's translation conjecture for the circle of integer radius

Source: Felix Huber, OEIS A386538, https://oeis.org/A386538.

Every simple lattice polygon in the closed region lies in the convex hull
of its lattice points. That hull is an admissible polygon whenever it has
positive area. Integer translations preserve the grid and its areas, so
every real center has a representative in the unit square, and every lattice
center is equivalent to the origin. Thus equality of the two maxima in
the source is equivalent to the universal upper bound below.
-/

namespace OMA.S_oeis_a386538

abbrev Pt := ℤ × ℤ

/-- Determinant of two lattice vectors. -/
def det (p q : Pt) : ℤ := p.1*q.2 - p.2*q.1

def turn (p q r : Pt) : ℤ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

/-- Add a point to the reversed monotone-chain stack, removing every
non-left turn. Input points arrive in lexicographic order on the lower
chain and in reverse lexicographic order on the upper chain. -/
def pushHull (p : Pt) : List Pt → List Pt
  | a :: b :: rest =>
    if 0 < turn b a p then p :: a :: b :: rest else pushHull p (b :: rest)
  | xs => p :: xs

def halfHull (pts : List Pt) : List Pt :=
  ((pts.foldl (fun stack p => pushHull p stack) []).reverse).dropLast

/-- Twice the area of the convex hull of lexicographically ordered points,
using Andrew's monotone chain and the shoelace formula. -/
def hullArea2 (pts : List Pt) : ℕ :=
  let polygon := halfHull pts ++ halfHull pts.reverse
  match polygon with
  | [] => 0
  | p :: ps => ((List.zipWith det (p :: ps) (ps ++ [p])).sum).natAbs

/-- With a center in the unit square these integer coordinates contain
each possible lattice point. The stored order is increasing. -/
def coords (k : ℕ) : List ℤ :=
  (List.range (2*k+2)).map (fun i => (i : ℤ) - (k : ℤ))

def grid (a b : ℕ) : List Pt :=
  (coords a).flatMap fun x => (coords b).map fun y => (x, y)

noncomputable def inside (a b : ℕ) (s t : ℝ) (p : Pt) : Bool := by
  classical
  exact decide ((b : ℝ)^2 * ((p.1 : ℝ)-s)^2 + (a : ℝ)^2 * ((p.2 : ℝ)-t)^2 ≤
    ((a : ℝ)*(b : ℝ))^2)

/-- Exact twice-area of the hull of all admissible lattice vertices. -/
noncomputable def area2 (a b : ℕ) (s t : ℝ) : ℕ :=
  hullArea2 ((grid a b).filter (inside a b s t))

/-- A radius-zero disk is a single point and has area zero. -/
noncomputable def diskArea2 (r : ℕ) (s t : ℝ) : ℕ :=
  if r = 0 then 0 else area2 r r s t

/-- Translating the center never increases the maximal polygon area. -/
theorem main : ∀ r : ℕ, ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    diskArea2 r s t ≤ diskArea2 r 0 0 := by
  sorry

end OMA.S_oeis_a386538
