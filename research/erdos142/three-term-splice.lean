import FormalConjectures.ErdosProblems.«142»
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! # Forbidden shifts for splicing two progression-free sets of integers

For ordered supports the two conditions on mixed endpoints implement the
two-witness splice proposed on the Erdős 142 three-term team board. If the
supports can interleave, two additional conditions test a midpoint from the
other support. The theorems apply to arbitrary sets of integers.
-/

namespace E142Splice

def shifted (B : Set ℤ) (t : ℤ) : Set ℤ := (fun b => b+t) '' B

/-- The two forbidden shifts when the endpoints come from different sets. -/
def MixedEndsOK (A B : Set ℤ) (t : ℤ) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, t ≠ 2*a-a'-b) ∧
  (∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, t ≠ a+b'-2*b)

/-- Each test keeps the translated midpoint out of a pair from the other set. -/
def SameEndsOK (A B : Set ℤ) (t : ℤ) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, 2*t ≠ a+a'-2*b) ∧
  (∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, 2*t ≠ 2*a-b-b')

theorem splice_iff {A B : Set ℤ} {t : ℤ}
    (hA : ThreeAPFree A) (hB : ThreeAPFree B)
    (hd : ∀ a ∈ A, ∀ b ∈ B, a ≠ b+t) :
    ThreeAPFree (A ∪ shifted B t) ↔ MixedEndsOK A B t ∧ SameEndsOK A B t := by
  have left {a : ℤ} (ha : a ∈ A) : a ∈ A ∪ shifted B t := Or.inl ha
  have right {b : ℤ} (hb : b ∈ B) : b+t ∈ A ∪ shifted B t := Or.inr ⟨b,hb,rfl⟩
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a ha a' ha' b hb he
      have eq := h (right hb) (left ha) (left ha') (by omega)
      exact hd _ ha _ hb eq.symm
    · intro a ha b hb b' hb' he
      have eq := h (left ha) (right hb) (right hb') (by omega)
      exact hd _ ha _ hb eq
    · intro a ha a' ha' b hb he
      have eq := h (left ha) (right hb) (left ha') (by omega)
      exact hd _ ha _ hb eq
    · intro a ha b hb b' hb' he
      have eq := h (right hb) (left ha) (right hb') (by omega)
      exact hd _ ha _ hb eq.symm
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ x hx y hy z hz he
    rcases hx with hx | ⟨x,hx,rfl⟩ <;>
      rcases hy with hy | ⟨y,hy,rfl⟩ <;>
      rcases hz with hz | ⟨z,hz,rfl⟩ <;> try dsimp only at he ⊢
    · exact hA hx hy hz he
    · exact (h1 y hy x hx z hz (by omega)).elim
    · exact (h3 x hx z hz y hy (by omega)).elim
    · exact (h2 x hx y hy z hz (by omega)).elim
    · exact (h1 y hy z hz x hx (by omega)).elim
    · exact (h4 y hy x hx z hz (by omega)).elim
    · exact (h2 z hz y hy x hx (by omega)).elim
    · have h := hB hx hy hz (by omega)
      omega

/-- When the left support precedes every point in the right one, only two
families of forbidden shifts remain. -/
theorem ordered_splice_iff {A B : Set ℤ} {t : ℤ}
    (hA : ThreeAPFree A) (hB : ThreeAPFree B)
    (ho : ∀ a ∈ A, ∀ b ∈ B, a < b+t) :
    ThreeAPFree (A ∪ shifted B t) ↔ MixedEndsOK A B t := by
  rw [splice_iff hA hB (fun a ha b hb => ne_of_lt (ho a ha b hb))]
  refine and_iff_left ?_
  constructor
  · intro a ha a' ha' b hb
    have := ho a ha b hb
    have := ho a' ha' b hb
    omega
  · intro a ha b hb b' hb'
    have := ho a ha b hb
    have := ho a ha b' hb'
    omega

/-- For separated supports these are exactly the offsets for which the
combined witness remains progression-free. Each forbidden offset is computed
from a triple of elements of the original witnesses. -/
def forbiddenOrdered (A B : Finset ℤ) : Finset ℤ :=
  (A.biUnion fun a => A.biUnion fun a' => B.image fun b => 2*a-a'-b) ∪
  (A.biUnion fun a => B.biUnion fun b => B.image fun b' => a+b'-2*b)

theorem mem_forbiddenOrdered_iff (A B : Finset ℤ) (t : ℤ) :
    t ∉ forbiddenOrdered A B ↔ MixedEndsOK (A : Set ℤ) (B : Set ℤ) t := by
  simp [forbiddenOrdered, MixedEndsOK, eq_comm]

theorem filter_ordered_shifts (A B T : Finset ℤ)
    (hA : ThreeAPFree (A : Set ℤ)) (hB : ThreeAPFree (B : Set ℤ))
    (ho : ∀ t ∈ T, ∀ a ∈ A, ∀ b ∈ B, a < b+t) :
    (open scoped Classical in
      T.filter (fun t => ThreeAPFree ((A : Set ℤ) ∪ shifted (B : Set ℤ) t))) =
      T \ forbiddenOrdered A B := by
  classical
  ext t
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨ht,hs⟩
    exact ⟨ht,(mem_forbiddenOrdered_iff _ _ _).mpr
      ((ordered_splice_iff hA hB (ho _ ht)).mp hs)⟩
  · rintro ⟨ht,hs⟩
    exact ⟨ht,(ordered_splice_iff hA hB (ho _ ht)).mpr
      ((mem_forbiddenOrdered_iff _ _ _).mp hs)⟩

end E142Splice
