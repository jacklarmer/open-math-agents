import SixEmbedding
import GridArithmetic

namespace Mod330

/-- All centered subset sums at each center of the smaller cyclic group are distinct. -/
def InternalUnique (B : Finset (ZMod 110)) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    (∑ x ∈ S, (x-a)) = (∑ x ∈ T, (x-a)) → S = T

/-- The residue is a difference of two subset sums at the indicated center. -/
def SameDifference (a : ZMod 110) (B : Finset (ZMod 110)) (d : ZMod 110) : Prop :=
  ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, (∑ x ∈ S, (x-a)) - (∑ x ∈ T, (x-a)) = d

private def sixEmbedding : ZMod 110 ↪ V := ⟨sixEmbed, sixEmbed_injective⟩

private theorem six_centered_map (a : ZMod 110) (S : Finset (ZMod 110)) :
    centeredSum (sixEmbed a) (S.map sixEmbedding) = sixEmbed (∑ x ∈ S, (x-a)) := by
  simp only [centeredSum, Finset.sum_map, map_sum, map_sub] <;> rfl

private theorem six_subset_map {A : Finset V} {B S : Finset (ZMod 110)} {a : ZMod 110}
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) (hS : S ⊆ B.erase a) :
    S.map sixEmbedding ⊆ A.erase (sixEmbed a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hne (sixEmbed_injective e), hB x hmem⟩

private theorem six_unique {A : Finset V} {B : Finset (ZMod 110)} (hA : Bad A)
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) : InternalUnique B := by
  intro a ha S hS T hT hsum
  by_contra hST
  apply hA.2.2.2.2
  refine ⟨sixEmbed a, hB a ha, S.map sixEmbedding, six_subset_map hB hS,
    T.map sixEmbedding, six_subset_map hB hT, fun eq => hST (Finset.map_inj.mp eq), ?_⟩
  rw [six_centered_map, six_centered_map, hsum]

private theorem six_outside_pair {A : Finset V} (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u.val % 3 ≠ 0 ∧ v.val % 3 ≠ 0 ∧ u.val % 3 = v.val % 3 := by
  let O := A.filter fun x => x.val % 3 ≠ 0
  have small : ({1,2} : Finset ℕ).card < O.card := by rw [show O.card = 3 from hthree]; decide
  have hits : Set.MapsTo (fun x : V => x.val % 3) (O : Set V) (({1,2} : Finset ℕ) : Set ℕ) := by
    intro x hx
    have ho := (Finset.mem_filter.mp hx).2
    change x.val % 3 ∈ ({1,2} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨u, hu, v, hv, huv, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small hits
  obtain ⟨huA, huo⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA, hvo⟩ := Finset.mem_filter.mp hv
  exact ⟨u, huA, v, hvA, huv, huo, hvo, heq⟩

private theorem outside_ne_embedding {u : V} (ho : u.val % 3 ≠ 0) (x : ZMod 110) :
    u ≠ sixEmbed x := fun e => ho ((mem_sixEmbed_range u).mp ⟨x, e.symm⟩)

private theorem outside_not_six_map {u : V} (ho : u.val % 3 ≠ 0) (S : Finset (ZMod 110)) :
    u ∉ S.map sixEmbedding := by
  intro hu
  obtain ⟨x, _, he⟩ := Finset.mem_map.mp hu
  exact outside_ne_embedding ho x he.symm

private theorem missing_six_difference {A : Finset V} {B : Finset (ZMod 110)} (hA : Bad A)
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) (huo : u.val % 3 ≠ 0) (hvo : v.val % 3 ≠ 0)
    {d : ZMod 110} (hd : sixEmbed d = u-v) :
    ∀ a ∈ B, ¬ SameDifference a B d := by
  rintro a ha ⟨S, hS, T, hT, hdiff⟩
  have diff : centeredSum (sixEmbed a) (S.map sixEmbedding) -
      centeredSum (sixEmbed a) (T.map sixEmbedding) = u-v := by
    rw [six_centered_map, six_centered_map, ← map_sub, hdiff, hd]
  apply hA.2.2.2.2
  refine ⟨sixEmbed a, hB a ha, insert v (S.map sixEmbedding),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_ne_embedding hvo a, hv⟩) (six_subset_map hB hS),
    insert u (T.map sixEmbedding),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_ne_embedding huo a, hu⟩) (six_subset_map hB hT),
    ?_, ?_⟩
  · intro eq
    have hv' : v ∈ insert u (T.map sixEmbedding) := eq ▸ Finset.mem_insert_self v (S.map sixEmbedding)
    exact (Finset.mem_insert.mp hv').elim huv.symm (outside_not_six_map hvo T)
  · simp only [centeredSum, Finset.sum_insert (outside_not_six_map hvo S),
      Finset.sum_insert (outside_not_six_map huo T)]
    change (v-sixEmbed a) + centeredSum (sixEmbed a) (S.map sixEmbedding) =
      (u-sixEmbed a) + centeredSum (sixEmbed a) (T.map sixEmbedding)
    linear_combination diff

/-- In a nine-set with precisely three outsiders, the six multiples become an
internally collision-free six-set after division by three. The difference of one
fixed pair of outsiders gives a nonzero residue absent at all six centers. -/
theorem six_multiple_lift {A : Finset V} (hA : Bad A) (h3 : (3 : V) ∈ A)
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ B : Finset (ZMod 110), B.card = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ InternalUnique B ∧
      ∃ d : ZMod 110, d ≠ 0 ∧ ∀ a ∈ B, ¬ SameDifference a B d := by
  let B := Finset.univ.filter fun x : ZMod 110 => sixEmbed x ∈ A
  have memB (x : ZMod 110) : x ∈ B ↔ sixEmbed x ∈ A := by simp [B]
  have sub (x : ZMod 110) (hx : x ∈ B) := (memB x).mp hx
  have image_eq : B.map sixEmbedding = A.filter fun x => x.val % 3 = 0 := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sub x hx, (mem_sixEmbed_range _).mp ⟨x, rfl⟩⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, rfl⟩ := (mem_sixEmbed_range y).mpr hy0
      exact ⟨x, (memB x).mpr hy, rfl⟩
  have hcard : B.card = 6 := by
    have cardEq := congrArg Finset.card image_eq
    rw [Finset.card_map] at cardEq
    have count := A.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
    rw [hthree, hA.1] at count
    omega
  obtain ⟨u, hu, v, hv, huv, huo, hvo, heq⟩ := six_outside_pair hthree
  have hdiff : (u-v).val % 3 = 0 := (grid_sub_mod_iff v u (by decide)).mpr heq.symm
  obtain ⟨d, hd⟩ := (mem_sixEmbed_range (u-v)).mpr hdiff
  refine ⟨B, hcard, (memB 0).mpr (by simpa using hA.2.1),
    (memB 1).mpr (by simpa only [sixEmbed_one] using h3), six_unique hA sub, d, ?_,
    missing_six_difference hA sub hu hv huv huo hvo hd⟩
  intro hz
  rw [hz, map_zero] at hd
  exact huv (sub_eq_zero.mp hd.symm)

end Mod330

#print axioms Mod330.six_multiple_lift
