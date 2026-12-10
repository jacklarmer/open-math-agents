import Coset390

namespace CenteredSymmetry

open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def HasCollision (A : Finset G) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

omit [AddCommGroup G] in
private theorem third {A : Finset G} (size : 3 ≤ A.card) (a b : G) :
    ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have sub : A ⊆ {a,b} := by
    intro x hx
    by_cases eq : x = a
    · simp [eq]
    · simp [h x hx eq]
  have := (card_le_card sub).trans (card_insert_le a {b})
  simp only [card_singleton] at this
  omega

private theorem progression {A : Finset G} {a x y : G} (ha : a∈A) (hx : x∈A) (hy : y∈A)
    (hxa : x≠a) (hya : y≠a) (hxy : x≠y) (hs : x+y=a+a) : HasCollision A := by
  have sub : ({x,y} : Finset G) ⊆ A.erase a := by
    simp [insert_subset_iff,singleton_subset_iff,mem_erase,hxa,hya,hx,hy]
  refine ⟨a,ha,∅,empty_subset _,{x,y},sub,(Finset.insert_ne_empty _ _).symm,?_⟩
  simp only [sum_empty, sum_insert (by simpa using hxy : x ∉ ({y} : Finset G)),sum_singleton]
  calc 0 = (x+y)-(a+a) := (sub_eq_zero.mpr hs).symm
       _ = x-a+(y-a) := by abel

private theorem distinct_pairs {A : Finset G} {a b c d : G}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A)
    (hba : b≠a) (hca : c≠a) (hda : d≠a) (hcd : c≠d) (hs : a+b=c+d) : HasCollision A := by
  have sub : ({c,d} : Finset G) ⊆ A.erase a := by
    simp [insert_subset_iff,singleton_subset_iff,mem_erase,hca,hda,hc,hd]
  refine ⟨a,ha,{b},by simp [hba,hb],{c,d},sub,?_,?_⟩
  · intro eq
    have sizes := congrArg Finset.card eq
    simp [hcd] at sizes
  · simp only [sum_insert (by simpa using hcd : c ∉ ({d} : Finset G)),sum_singleton]
    calc b-a = (a+b)-(a+a) := by abel
         _ = c-a+(d-a) := by rw [hs]; abel

/-- A set of at least three points with distinct subset sums at every anchor
has no nonidentity translation carrying it into itself. -/
theorem translation_eq_zero {A : Finset G} (size : 3 ≤ A.card) (unique : ¬ HasCollision A)
    (t : G) (stable : ∀ x ∈ A, x+t ∈ A) : t=0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have hb := stable a ha
  have hba : a+t ≠ a := by simpa using hn
  by_cases double : t+t=0
  · obtain ⟨c,hc,hca,hcb⟩ := third size a (a+t)
    have hct : c+t ≠ a := by
      intro eq
      have next := congrArg (· + t) eq
      rw [add_assoc, double, add_zero] at next
      exact hcb next
    exact unique (distinct_pairs ha (stable c hc) hb hc hct hba hca hcb.symm (by abel))
  · have hh := stable _ hb
    have ne : a ≠ a+t+t := by
      rw [add_assoc]
      simpa using double
    exact unique (progression hb ha hh hba.symm (by simpa using hn) ne (by abel))

/-- A reflection preserving a collision-free set of at least three points
fixes its members individually, in every abelian group. -/
theorem reflection_fixes {A : Finset G} (size : 3 ≤ A.card) (unique : ¬ HasCollision A)
    (t : G) (stable : ∀ x ∈ A, t-x ∈ A) (a : G) (ha : a∈A) : t-a=a := by
  by_contra hba
  have hb := stable a ha
  obtain ⟨c,hc,hca,hcb⟩ := third size a (t-a)
  by_cases fixed : t-c=c
  · have hs : a+(t-a)=c+c := by
      calc a+(t-a) = t := by abel
           _ = c+c := sub_eq_iff_eq_add.mp fixed
    exact unique (progression hc ha hb hca.symm hcb.symm (Ne.symm hba) hs)
  · have hda : t-c≠a := by
      intro h
      exact hcb (by rw [←h]; abel)
    exact unique (distinct_pairs ha hb hc (stable _ hc) hba hca hda (Ne.symm fixed) (by abel))

end CenteredSymmetry

namespace Mod390

/-- In Z/390 no reflection preserves a collision-free set of size at least three. -/
theorem no_reflection {A : Finset V} (size : 3 ≤ A.card) (unique : ¬ Collision A)
    (t : V) : ¬ ∀ x ∈ A, t-x ∈ A := by
  intro stable
  have fixes := CenteredSymmetry.reflection_fixes size unique t stable
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have twoRoots : ∀ x : V, x+x=0 → x=0 ∨ x=195 := by decide +kernel
  have sub : A ⊆ {a,a+195} := by
    intro x hx
    have t1 := sub_eq_iff_eq_add.mp (fixes a ha)
    have t2 := sub_eq_iff_eq_add.mp (fixes x hx)
    have same : (x-a)+(x-a)=0 := by
      calc (x-a)+(x-a) = (x+x)-(a+a) := by abel
           _ = 0 := sub_eq_zero.mpr (t2.symm.trans t1)
    rcases twoRoots _ same with z | d
    · simp [sub_eq_zero.mp z]
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
        rw [sub_eq_iff_eq_add.mp d,add_comm]))
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le a {a+195})
  simp only [Finset.card_singleton] at bound
  omega

end Mod390

#print axioms CenteredSymmetry.translation_eq_zero
#print axioms CenteredSymmetry.reflection_fixes
#print axioms Mod390.no_reflection
