import Symmetries390

namespace CenteredSymmetry

/-- On a collision-free set of size at least three, the common linear part
of two stabilizing affine maps determines their offset. -/
theorem offset_unique {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (size : 3 ≤ A.card) (unique : ¬ HasCollision A) {f : G → G} {s t : G}
    (fwd : ∀ x ∈ A, f x+s ∈ A) (onto : ∀ y ∈ A, ∃ x ∈ A, f x+t=y) : s=t := by
  apply sub_eq_zero.mp
  apply translation_eq_zero size unique
  intro y hy
  obtain ⟨x,hx,rfl⟩ := onto y hy
  rw [show f x+t+(s-t)=f x+s by abel]
  exact fwd x hx

def Stabilizes {R : Type*} [CommRing R] (u s : R) (A : Finset R) : Prop :=
  (∀ x ∈ A, u*x+s ∈ A) ∧ ∀ y ∈ A, ∃ x ∈ A, u*x+s=y

/-- Every two affine symmetries of a centered-collision-free set of size at
least three commute throughout the ambient commutative ring. -/
theorem stabilizer_commutes {R : Type*} [CommRing R] [DecidableEq R] {A : Finset R}
    (size : 3 ≤ A.card) (unique : ¬ HasCollision A) {u v s t : R}
    (f : Stabilizes u s A) (g : Stabilizes v t A) (x : R) :
    u*(v*x+t)+s = v*(u*x+s)+t := by
  have offset : u*t+s = v*s+t := by
    apply offset_unique size unique (f := fun z => (u*v)*z)
    · intro z hz
      have h := f.1 _ (g.1 z hz)
      rwa [show u*(v*z+t)+s = (u*v)*z+(u*t+s) by ring] at h
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := g.2 y hy
      obtain ⟨z,hz,rfl⟩ := f.2 w hw
      exact ⟨z,hz,by ring⟩
  calc u*(v*x+t)+s = (u*v)*x+(u*t+s) := by ring
       _ = (u*v)*x+(v*s+t) := by rw [offset]
       _ = v*(u*x+s)+t := by ring

end CenteredSymmetry

#print axioms CenteredSymmetry.offset_unique
#print axioms CenteredSymmetry.stabilizer_commutes
