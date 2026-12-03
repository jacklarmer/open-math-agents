import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import ManyOutsideEndpoint
import CompactNumericFourthFirst
import SixClosed
import SixSemantics
import SixMultipleLift
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Sublists


/-!
# Two residual collision problems modulo 330

Normalize an even-to-odd difference of least gcd by translation and scaling.
A gcd of at least five forces a common-coordinate constraint modulo 5 and 11.
Generation and projected capacities then leave zero as the only even point.
A gcd of at least eleven cannot accommodate the eight odd points. For gcd
five, the images modulo 110 lie at zero and on two axes. A finite certificate
exhibits four different subsets with the same centered sum for each of the
3,432 possible projected profiles. Each such fiber has capacity three.

The remaining gcd is three. Among the normalized nine-sets containing 0 and 3,
choose one whose least further element is as small as possible. This bounds its
value under every admissible change of even anchor and unit. The zero
class modulo three has capacity six. When it is full, the four further
multiples of three join the two anchors, leaving exactly three outsiders.
When it has at most five points, at least four outsiders must be handled.
Both residual problems ask for two explicit, distinct subsets having the
same centered sum at an anchor.

The parent reduction supplies the projected-capacity formulation. It credits
the nonunit reduction of @oglesbyn and the four-modulus analysis of @manolosake.
-/
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1
section
open Finset
private theorem recover_left {α : Type*} [DecidableEq α] {U V B C : Finset α}
    (hu : U ⊆ B) (hv : V ⊆ C) (hd : Disjoint B C) : (U ∪ V) ∩ B = U := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact (disjoint_left.mp hd hx (hv h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

private theorem zero_block_fiber {α G : Type*} [DecidableEq α] [AddCommMonoid G] [DecidableEq G]
    (B C : Finset α) (hd : Disjoint B C) (w : α → G) (hz : ∀ x ∈ B, w x = 0) (r : G) :
    2 ^ B.card * (C.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card ≤
      ((B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let F := C.powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have h := card_le_card_of_injOn (s := B.powerset ×ˢ F)
    (t := (B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r))
    (fun uv : Finset α × Finset α => uv.1 ∪ uv.2) (by
      rintro ⟨U, V⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have subU := mem_powerset.mp hu
      obtain ⟨hvC, hev⟩ := mem_filter.mp hv
      have subV := mem_powerset.mp hvC
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union subU subV), ?_⟩
      rw [sum_union (hd.mono subU subV), sum_eq_zero (fun x hx => hz x (subU hx)), zero_add]
      exact hev) (by
      rintro ⟨U, V⟩ huv ⟨U', V'⟩ hu'v' he
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hu', hv'⟩ := mem_product.mp hu'v'
      have hU := mem_powerset.mp hu
      have hV := mem_powerset.mp (mem_filter.mp hv).1
      have hU' := mem_powerset.mp hu'
      have hV' := mem_powerset.mp (mem_filter.mp hv').1
      change U ∪ V = U' ∪ V' at he
      have he' : V ∪ U = V' ∪ U' := by simpa only [union_comm V U, union_comm V' U'] using he
      exact Prod.ext
        ((recover_left hU hV hd).symm.trans ((congrArg (· ∩ B) he).trans (recover_left hU' hV' hd)))
        ((recover_left hV hU hd.symm).symm.trans ((congrArg (· ∩ C) he').trans (recover_left hV' hU' hd.symm))))
  simpa only [card_product, card_powerset, F] using h

private theorem overflow_of_zero_block {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [DecidableEq G] [Fintype G] (X B : Finset α) (hB : B ⊆ X)
    (w : α → G) (hz : ∀ x ∈ B, w x = 0) (cap : ℕ)
    (hsize : Fintype.card G * (cap / (2 ^ B.card)) < 2 ^ (X.card - B.card)) :
    ∃ r : G, cap < (X.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let C := X \ B
  have size : (univ : Finset G).card * (cap / 2 ^ B.card) < C.powerset.card := by
    simpa [C, card_sdiff_of_subset hB] using hsize
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun S : Finset α => ∑ x ∈ S, w x) (fun _ _ => mem_univ _) size
  have hd : Disjoint B C := disjoint_sdiff_self_right
  have hfill : B ∪ C = X := union_sdiff_of_subset hB
  have hb := zero_block_fiber B C hd w hz r
  rw [hfill] at hb
  refine ⟨r, lt_of_lt_of_le ?_ hb⟩
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hr

private theorem overflow_330 (A B : Finset (ZMod 330)) (a : ZMod 330) (d : ℕ)
    (hA : A.card = 9) (ha : a ∈ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hB : B ⊆ A.erase a) (hsame : ∀ x ∈ B, x.val % d = a.val % d)
    (hnum : d * ((330 / d) / 2 ^ B.card) < 2 ^ (8 - B.card)) :
    ∃ r < d, 330 / d < ((A.erase a).powerset.filter
      (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let π := ZMod.castHom hdiv (ZMod d)
  have project (z : ZMod 330) : (π z).val = z.val % d := by
    rw [show π z = (z.val : ZMod d) by rw [ZMod.castHom_apply, ZMod.cast_eq_val]]
    exact ZMod.val_natCast _ _
  have hz (x : ZMod 330) (hx : x ∈ B) : π (x - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact ZMod.val_injective d (by simpa only [project] using hsame x hx)
  obtain ⟨r, hr⟩ := overflow_of_zero_block (A.erase a) B hB (fun x => π (x - a))
    hz (330 / d) (by simpa only [ZMod.card, card_erase_of_mem ha, hA] using hnum)
  refine ⟨r.val, r.val_lt, hr.trans_le (card_le_card ?_)⟩
  intro S hS
  obtain ⟨hS, he⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hS, ?_⟩
  rw [← project, map_sum, he]

private theorem prefix_overflow_330 (A U : Finset (ZMod 330)) (d b t : ℕ)
    (hA : A.card = 9) (hU : U ⊆ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hmany : t < (U.filter (fun x => x.val % d = b)).card)
    (hnum : d * ((330 / d) / 2 ^ t) < 2 ^ (8 - t)) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
      330 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  obtain ⟨V, hV, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hmany)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < V.card by omega)
  have sub : V ⊆ A := hV.trans ((filter_subset _ U).trans hU)
  have hclass : ∀ x ∈ V, x.val % d = b := fun x hx => (mem_filter.mp (hV hx)).2
  refine ⟨a, sub ha, d, hd, hdiv, ?_⟩
  exact overflow_330 A (V.erase a) a d hA (sub ha) hd hdiv (erase_subset_erase a sub)
    (fun x hx => (hclass x (mem_erase.mp hx).2).trans (hclass a ha).symm)
    (by simpa only [card_erase_of_mem ha, hcard, Nat.succ_sub_one] using hnum)
end

private theorem gcd_mod_value (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

private theorem gcd_val_unit_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (z : ZMod n) :
    ((u : ZMod n) * z).val.gcd n = z.val.gcd n := by
  rw [ZMod.val_mul, gcd_mod_value]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

private theorem exists_unit_mul_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * z = (z.val.gcd n : ZMod n) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd n = d := by
    rw [hz, gcd_val_unit_mul, ZMod.val_natCast, gcd_mod_value, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

private theorem exists_unit_mul_gcd330 (z : ZMod 330) :
    ∃ u : (ZMod 330)ˣ, (u : ZMod 330) * z = (z.val.gcd 330 : ZMod 330) :=
  exists_unit_mul_gcd z

private theorem odd_nonunit_gcd330 {z : ZMod 330} (hodd : Odd z.val) (hunit : ¬ IsUnit z) :
    z.val.gcd 330 ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by
  have hd := Nat.gcd_dvd_right z.val 330
  have ho := Odd.of_dvd_nat hodd (Nat.gcd_dvd_left z.val 330)
  have hn : z.val.gcd 330 ≠ 1 := by
    intro h
    apply hunit
    simpa using (ZMod.isUnit_iff_coprime z.val 330).2 h
  have cases' : ∀ k : Fin 331, k.val ∣ 330 → k.val % 2 = 1 → k.val ≠ 1 →
      k.val ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by decide +kernel
  exact cases' ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (Nat.odd_iff.mp ho) hn

private theorem affine_generation (A : Finset (ZMod 330)) (u : (ZMod 330)ˣ) (t : (ZMod 330))
    (hzero : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set (ZMod 330)) = ⊤) :
    AddSubgroup.closure ((A.image (fun x : (ZMod 330) => (u : (ZMod 330)) * (x-t))) : Set (ZMod 330)) = ⊤ := by
  let K := AddSubgroup.closure ((A.image (fun x : (ZMod 330) => (u : (ZMod 330)) * (x-t))) : Set (ZMod 330))
  let scale : (ZMod 330) →+ (ZMod 330) := {
    toFun := fun x => (u : (ZMod 330)) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y }
  have image_mem (x : (ZMod 330)) (hx : x ∈ A) : (u : (ZMod 330)) * (x-t) ∈ K :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have cover : AddSubgroup.closure (A : Set (ZMod 330)) ≤ K.comap scale := by
    apply (AddSubgroup.closure_le (K.comap scale)).mpr
    intro x hx
    change (u : (ZMod 330)) * x ∈ K
    have h := K.sub_mem (image_mem x hx) (image_mem 0 hzero)
    convert h using 1
    ring
  rw [hgen] at cover
  apply top_unique
  intro y _
  have h := cover (show ((u⁻¹ : (ZMod 330)ˣ) : (ZMod 330)) * y ∈ (⊤ : AddSubgroup (ZMod 330)) from trivial)
  change (u : (ZMod 330)) * (((u⁻¹ : (ZMod 330)ˣ) : (ZMod 330)) * y) ∈ K at h
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using h



private theorem odd_gcd_cases : ∀ k : Fin 330, k.val % 2 = 1 →
    (33 ≤ k.val.gcd 330 → k.val % 11 = 0) ∧
    (11 ≤ k.val.gcd 330 → k.val % 11 = 0 ∨ k.val % 15 = 0) := by
  decide +kernel

private theorem odd_mid_val_classes {x : (ZMod 330)} (ho : x.val % 2 = 1) (h : 11 ≤ x.val.gcd 330) :
    x.val % 11 = 0 ∨ x.val % 15 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).2 h

private theorem cross_grid_axis_of_pair {α : Type*} {E O : Finset α} (row col : α → ℕ)
    (hmany : 4 < O.card)
    (hcap : ∀ i j, (O.filter fun y => row y = i ∧ col y = j).card ≤ 2)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, row x = row y ∨ col x = col y)
    {a b : α} (ha : a ∈ E) (hb : b ∈ E) (hdiff : row a ≠ row b ∨ col a ≠ col b) :
    ((∀ x ∈ E, row x = row a) ∧ ∀ y ∈ O, row y = row a) ∨
    ((∀ x ∈ E, col x = col a) ∧ ∀ y ∈ O, col y = col a) := by
  classical
  let cell (i j : ℕ) := O.filter fun y => row y = i ∧ col y = j
  have single (i j : ℕ) (hall : ∀ y ∈ O, row y = i ∧ col y = j) : False := by
    have sub : O ⊆ cell i j := fun y hy => Finset.mem_filter.mpr ⟨hy, hall y hy⟩
    exact (not_le_of_gt hmany) ((Finset.card_le_card sub).trans ((hcap i j).trans (by decide)))
  by_cases hr : row a = row b
  · have hc : col a ≠ col b := hdiff.resolve_left (by simpa using hr)
    have hrow (y) (hy : y ∈ O) : row y = row a := by
      have := hcross a ha y hy
      have := hcross b hb y hy
      grind
    refine Or.inl ⟨?_, hrow⟩
    intro x hx
    by_contra off
    apply single (row a) (col x)
    intro y hy
    have := hcross x hx y hy
    have := hrow y hy
    grind
  · by_cases hc : col a = col b
    · have hcol (y) (hy : y ∈ O) : col y = col a := by
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      refine Or.inr ⟨?_, hcol⟩
      intro x hx
      by_contra off
      apply single (row x) (col a)
      intro y hy
      have := hcross x hx y hy
      have := hcol y hy
      grind
    · have sub : O ⊆ cell (row a) (col b) ∪ cell (row b) (col a) := by
        intro y hy
        simp only [cell, Finset.mem_union, Finset.mem_filter, hy, true_and]
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      have hsum := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have hone : (cell (row a) (col b)).card ≤ 2 := hcap _ _
      have htwo : (cell (row b) (col a)).card ≤ 2 := hcap _ _
      omega

private theorem grid_sub_mod_iff (x y : (ZMod 330)) {d : ℕ} [NeZero d] (hd : d ∣ 330) :
    (y-x).val % d = 0 ↔ x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have v (a : (ZMod 330)) : (f a).val = a.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [← v, ← v, ← v, map_sub]
  rw [← ZMod.val_zero (n := d)]
  rw [(ZMod.val_injective d).eq_iff, (ZMod.val_injective d).eq_iff, sub_eq_zero, eq_comm]

private theorem odd_gcd_5_or_11 : ∀ k : Fin 330, k.val % 2 = 1 →
    5 ≤ k.val.gcd 330 → k.val % 5 = 0 ∨ k.val % 11 = 0 := by
  decide +kernel

private theorem grid_cross_agree (x y : (ZMod 330)) (hpar : x.val % 2 ≠ y.val % 2)
    (hmin : 5 ≤ (y-x).val.gcd 330) :
    x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
  have hodd : (y-x).val % 2 ≠ 0 := fun h => hpar ((grid_sub_mod_iff x y (by decide)).mp h)
  exact (odd_gcd_5_or_11 ⟨_, (y-x).val_lt⟩ (by change (y-x).val % 2 = 1; omega) hmin).imp
    (grid_sub_mod_iff x y (by decide)).mp (grid_sub_mod_iff x y (by decide)).mp

private theorem grid_same_55 (x y : (ZMod 330)) (h5 : x.val % 5 = y.val % 5)
    (h11 : x.val % 11 = y.val % 11) : x.val % 55 = y.val % 55 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 11)).mp ⟨h5, h11⟩

private theorem grid_same_110 (x y : (ZMod 330)) (h2 : x.val % 2 = y.val % 2)
    (h5 : x.val % 5 = y.val % 5) (h11 : x.val % 11 = y.val % 11) :
    x.val % 110 = y.val % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 55)).mp
    ⟨h2, grid_same_55 x y h5 h11⟩

private theorem not_all_same_mod_of_generation {B : Finset (ZMod 330)} {d c : ℕ}
    (hd : 1 < d) (hdvd : d ∣ 330) (h0 : 0 ∈ B)
    (htop : AddSubgroup.closure (B : Set (ZMod 330)) = ⊤) :
    ¬ (∀ x ∈ B, x.val % d = c) := by
  intro hB
  have hc : 0 = c := by simpa using hB 0 h0
  let φ := ZMod.castHom hdvd (ZMod d)
  have hker : AddSubgroup.closure (B : Set (ZMod 330)) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom hdvd (ZMod d) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr ((hB x hx).trans hc.symm)
  rw [htop] at hker
  have h1 := hker (show (1 : (ZMod 330)) ∈ (⊤ : AddSubgroup (ZMod 330)) from trivial)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd, ZMod.val_zero] at hv
  omega

private theorem parity_split (B : Finset (ZMod 330)) :
    (B.filter fun x => x.val % 2 = 0).card + (B.filter fun x => x.val % 2 = 1).card = B.card := by
  have eq : (B.filter fun x => ¬ x.val % 2 = 0) = B.filter fun x => x.val % 2 = 1 := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  simpa only [← eq] using B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)



/- Every nine-point profile on the two admissible axes containing 0 and 5
has an anchor with four distinct subsets giving one residue modulo 110. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem axis_profiles_over {P : Finset (ZMod 110)}
    (hsub : P ⊆ ({0, 5, 11, 15, 25, 33, 35, 45, 55, 65, 75, 77, 85, 95, 99, 105} : Finset (ZMod 110))) (h0 : 0 ∈ P) (h5 : 5 ∈ P) (hc : P.card = 9) :
    ∃ a ∈ P, ∃ r : ZMod 110,
      3 < ((P.erase a).powerset.filter (fun S => (∑ x ∈ S, (x-a)) = r)).card := by
  let entries : List (ℕ × (ZMod 110)) :=
    [(1,0), (2,5), (4,11), (8,15), (16,25), (32,33), (64,35), (128,45),
     (256,55), (512,65), (1024,75), (2048,77), (4096,85), (8192,95),
     (16384,99), (32768,105)]

  let decode (mask : ℕ) : Finset (ZMod 110) :=
    ((entries.filter fun p => (mask &&& p.1) == p.1).map Prod.snd).toFinset

  let pool : List ℕ := (entries.drop 2).map Prod.fst

  let profile (l : List ℕ) : ℕ := l.foldr (· ||| ·) 3

  have mem_decode {m : ℕ} {x : (ZMod 110)} :
      x ∈ decode m ↔ ∃ p ∈ entries, (m &&& p.1) = p.1 ∧ p.2 = x := by
    simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    grind

  have decode_mono {m s : ℕ} (h : (m &&& s) = s) : decode s ⊆ decode m := by
    intro x hx
    obtain ⟨p,hp,hb,rfl⟩ := mem_decode.mp hx
    apply mem_decode.mpr
    refine ⟨p,hp,?_,rfl⟩
    calc m &&& p.1 = m &&& (s &&& p.1) := by rw [hb]
         _ = p.1 := by rw [← Nat.land_assoc,h,hb]

  have single_bit (m n i : ℕ) :
      ((m ||| n) &&& 2^i) = 2^i ↔ (m &&& 2^i) = 2^i ∨ (n &&& 2^i) = 2^i := by
    simp only [Nat.and_two_pow, Nat.testBit_or]
    cases m.testBit i <;> cases n.testBit i <;> simp

  have decode_union (m n : ℕ) : decode (m ||| n) = decode m ∪ decode n := by
    have powers : entries.all (fun p => p.1 == 2 ^ p.1.log2) = true := by decide
    ext x
    simp only [Finset.mem_union, mem_decode]
    constructor
    · rintro ⟨p, hp, hb, rfl⟩
      have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
      have sep : ((m ||| n) &&& p.1) = p.1 ↔ (m &&& p.1) = p.1 ∨ (n &&& p.1) = p.1 := by
        conv => lhs; rw [eqp]
        conv => rhs; rw [eqp]
        exact single_bit _ _ _
      rcases sep.mp hb with h | h
      · exact Or.inl ⟨p,hp,h,rfl⟩
      · exact Or.inr ⟨p,hp,h,rfl⟩
    · rintro (⟨p,hp,hb,rfl⟩ | ⟨p,hp,hb,rfl⟩)
      all_goals
        refine ⟨p, hp, ?_, rfl⟩
        have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
        rw [eqp] at hb ⊢
        exact (single_bit _ _ _).mpr (by first | exact Or.inl hb | exact Or.inr hb)

  have profile_subset {A : Finset (ZMod 110)} (h0 : (0:(ZMod 110)) ∈ A) (h5 : (5:(ZMod 110)) ∈ A)
      (l : List (ℕ × (ZMod 110))) (hv : ∀ p ∈ l, p ∈ entries ∧ p.2 ∈ A) :
      decode (profile (l.map Prod.fst)) ⊆ A := by
    have single : entries.all (fun p => decide (decode p.1 = {p.2})) = true := by decide
    induction l with
    | nil =>
      have h : decode (profile []) = {(0:(ZMod 110)), 5} := by decide
      change decode (profile []) ⊆ A
      rw [h]
      exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h5)
    | cons p ps ih =>
      change decode (p.1 ||| profile (ps.map Prod.fst)) ⊆ A
      rw [decode_union, of_decide_eq_true (List.all_eq_true.mp single p (hv p (by simp)).1)]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hv p (by simp)).2)
        (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

  have exists_profile {A : Finset (ZMod 110)} (hsub : A ⊆ (entries.map Prod.snd).toFinset)
      (h0 : 0 ∈ A) (h5 : 5 ∈ A) (hc : A.card = 9) :
      ∃ l ∈ pool.sublistsLen 7, decode (profile l) ⊆ A := by
    let t := entries.drop 2
    let keep := t.filter (fun p => decide (p.2 ∈ A))
    have below : keep.Sublist t := List.filter_sublist
    have rest : entries = (1,0) :: (2,5) :: t := rfl
    have exclude : (0:(ZMod 110)) ∉ t.map Prod.snd ∧ (5:(ZMod 110)) ∉ t.map Prod.snd := by decide
    have nodup : (t.map Prod.snd).Nodup := by decide
    have same : (keep.map Prod.snd).toFinset = (A.erase 0).erase 5 := by
      ext x
      simp only [keep, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_erase]
      constructor
      · rintro ⟨p, ⟨hp,hx⟩, rfl⟩
        have hm : p.2 ∈ t.map Prod.snd := List.mem_map.mpr ⟨p,hp,rfl⟩
        exact ⟨fun he => exclude.2 (he ▸ hm), fun he => exclude.1 (he ▸ hm), hx⟩
      · rintro ⟨h5',h0',hx⟩
        have hm := hsub hx
        rw [rest] at hm
        simp only [List.map_cons, List.mem_toFinset, List.mem_cons] at hm
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((hm.resolve_left h0').resolve_left h5')
        exact ⟨p,⟨hp,hx⟩,rfl⟩
    have len := List.toFinset_card_of_nodup ((below.map Prod.snd).nodup nodup)
    rw [same, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide,h5⟩),
      Finset.card_erase_of_mem h0, hc] at len
    refine ⟨keep.map Prod.fst, List.mem_sublistsLen.mpr ⟨below.map _, by simpa using len.symm⟩,
      profile_subset h0 h5 keep ?_⟩
    intro p hp
    obtain ⟨hm, ha⟩ := List.mem_filter.mp hp
    exact ⟨by rw [rest]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),
      of_decide_eq_true ha⟩
  have allowed : (entries.map Prod.snd).toFinset = ({0, 5, 11, 15, 25, 33, 35, 45, 55, 65, 75, 77, 85, 95, 99, 105} : Finset (ZMod 110)) := by decide
  obtain ⟨l, hl, hP⟩ := exists_profile (by rw [allowed]; exact hsub) h0 h5 hc
  let table : List (ℕ × ZMod 110 × ZMod 110 × List ℕ) := [
    (218, 25, 0, [0, 72, 130, 202]),
    (722, 35, 0, [0, 144, 514, 658]),
    (842, 35, 0, [0, 264, 514, 778]),
    (922, 5, 60, [144, 264, 512, 912]),
    (1114, 75, 0, [0, 24, 66, 90]),
    (1434, 5, 70, [152, 272, 1024, 1424]),
    (1480, 45, 0, [0, 320, 1032, 1352]),
    (1490, 5, 70, [192, 272, 1024, 1424]),
    (1562, 15, 0, [0, 18, 1536, 1554]),
    (1729, 0, 0, [0, 640, 1088, 1728]),
    (1802, 65, 0, [0, 10, 1280, 1290]),
    (1874, 5, 70, [272, 1024, 1616, 1792]),
    (1922, 5, 0, [0, 768, 1152, 1920]),
    (2234, 15, 0, [0, 18, 2208, 2226]),
    (2418, 55, 60, [2, 80, 2082, 2160]),
    (2474, 55, 60, [2, 136, 2082, 2216]),
    (2675, 0, 65, [82, 512, 2162, 2592]),
    (2721, 0, 0, [0, 640, 2080, 2720]),
    (2858, 5, 0, [0, 768, 2088, 2856]),
    (3169, 0, 0, [0, 1088, 2080, 3168]),
    (3378, 55, 80, [16, 1026, 2096, 3106]),
    (4378, 15, 0, [0, 18, 4352, 4370]),
    (4490, 85, 0, [0, 136, 258, 394]),
    (4546, 45, 0, [0, 320, 4098, 4418]),
    (4698, 5, 90, [536, 576, 4104, 4696]),
    (4746, 65, 0, [0, 10, 4224, 4234]),
    (4753, 0, 0, [0, 640, 4112, 4752]),
    (4930, 5, 0, [0, 768, 4160, 4928]),
    (5201, 0, 0, [0, 1088, 4112, 5200]),
    (5258, 45, 0, [0, 1032, 4098, 5130]),
    (5266, 25, 0, [0, 130, 5120, 5250]),
    (5450, 5, 80, [320, 1032, 4096, 5192]),
    (5698, 75, 0, [0, 66, 4608, 4674]),
    (5906, 5, 20, [16, 784, 1536, 4352]),
    (6193, 0, 0, [0, 2080, 4112, 6192]),
    (6250, 5, 0, [0, 2088, 4160, 6248]),
    (6498, 55, 90, [64, 2144, 4098, 6178]),
    (7331, 0, 50, [130, 2210, 5120, 7200]),
    (7458, 55, 0, [0, 2080, 5122, 7202]),
    (7714, 75, 0, [0, 2082, 4608, 6690]),
    (8346, 15, 0, [0, 18, 8320, 8338]),
    (8538, 5, 30, [24, 64, 8272, 8448]),
    (8650, 15, 20, [64, 130, 8384, 8514]),
    (8656, 95, 0, [0, 192, 272, 464]),
    (8778, 65, 0, [0, 10, 8256, 8266]),
    (8841, 0, 0, [0, 640, 8200, 8840]),
    (8978, 5, 0, [0, 768, 8208, 8976]),
    (9154, 5, 90, [384, 576, 8192, 8960]),
    (9289, 0, 0, [0, 1088, 8200, 9288]),
    (9362, 5, 0, [0, 1152, 8208, 9360]),
    (9410, 95, 0, [0, 192, 1026, 1218]),
    (9490, 95, 0, [0, 272, 1026, 1298]),
    (9538, 75, 0, [0, 66, 8448, 8514]),
    (9610, 5, 100, [392, 8200, 9352, 9472]),
    (9738, 95, 0, [0, 520, 1026, 1546]),
    (9810, 5, 90, [576, 1040, 8192, 8784]),
    (10281, 0, 0, [0, 2080, 8200, 10280]),
    (10467, 0, 35, [64, 2144, 8322, 10402]),
    (10658, 55, 100, [128, 2208, 8194, 10274]),
    (11042, 55, 0, [0, 2080, 8706, 10786]),
    (11810, 95, 0, [0, 1026, 2592, 3618]),
    (12313, 0, 0, [0, 4112, 8200, 12312]),
    (12370, 5, 0, [0, 4160, 8208, 12368]),
    (12490, 5, 10, [8, 4168, 4224, 8256]),
    (12616, 35, 0, [0, 264, 12288, 12552]),
    (12690, 5, 0, [0, 400, 8208, 12544]),
    (12866, 35, 0, [0, 514, 12288, 12802]),
    (13066, 5, 90, [4104, 4872, 8192, 8960]),
    (13186, 5, 40, [128, 896, 8704, 12672]),
    (13570, 85, 0, [0, 258, 9216, 9474]),
    (13840, 25, 0, [0, 5120, 8704, 13824]),
    (13954, 5, 40, [128, 5120, 8704, 9856]),
    (16542, 15, 0, [0, 18, 16516, 16534]),
    (16726, 55, 60, [2, 80, 16390, 16468]),
    (16782, 55, 60, [2, 136, 16390, 16524]),
    (16983, 0, 65, [82, 512, 16470, 16900]),
    (17029, 0, 0, [0, 640, 16388, 17028]),
    (17166, 5, 0, [0, 768, 16396, 17164]),
    (17477, 0, 0, [0, 1088, 16388, 17476]),
    (17686, 55, 80, [16, 1026, 16404, 17414]),
    (18469, 0, 0, [0, 2080, 16388, 18468]),
    (20501, 0, 0, [0, 4112, 16388, 20500]),
    (20558, 5, 0, [0, 4160, 16396, 20556]),
    (20806, 55, 90, [64, 4098, 16452, 20486]),
    (21639, 0, 50, [130, 5120, 16518, 21508]),
    (21766, 55, 0, [0, 5122, 16388, 21510]),
    (22022, 75, 0, [0, 4608, 16390, 20998]),
    (24589, 0, 0, [0, 8200, 16388, 24588]),
    (24775, 0, 35, [64, 8322, 16452, 24710]),
    (24966, 55, 100, [128, 8194, 16516, 24582]),
    (25350, 55, 0, [0, 8706, 16388, 25094]),
    (26118, 95, 0, [0, 1026, 16900, 17926]),
    (32858, 15, 0, [0, 18, 32832, 32850]),
    (33170, 25, 0, [0, 130, 33024, 33154]),
    (33226, 5, 40, [72, 128, 32904, 33024]),
    (33306, 65, 0, [0, 10, 32784, 32794]),
    (33411, 0, 0, [0, 640, 32770, 33410]),
    (33618, 5, 100, [336, 32768, 33360, 33536]),
    (33859, 0, 0, [0, 1088, 32770, 33858]),
    (33930, 5, 0, [0, 1152, 32776, 33928]),
    (34074, 5, 10, [8, 1280, 32784, 34056]),
    (34576, 65, 0, [0, 1280, 32784, 34064]),
    (34851, 0, 0, [0, 2080, 32770, 34850]),
    (36883, 0, 0, [0, 4112, 32770, 36882]),
    (36938, 5, 0, [0, 4160, 32776, 36936]),
    (37634, 85, 0, [0, 258, 33280, 33538]),
    (38154, 5, 10, [8, 1280, 34056, 37120]),
    (38274, 5, 40, [128, 5120, 33024, 34176]),
    (38410, 5, 70, [520, 1024, 33800, 36864]),
    (40971, 0, 0, [0, 8200, 32770, 40970]),
    (41170, 5, 20, [16, 8320, 32832, 41040]),
    (41298, 5, 20, [16, 32832, 41040, 41216]),
    (41346, 105, 0, [0, 384, 8194, 8578]),
    (41538, 105, 0, [0, 576, 8194, 8770]),
    (42002, 105, 0, [0, 1040, 8194, 9234]),
    (42754, 5, 100, [9472, 32768, 33536, 42496]),
    (45186, 45, 0, [0, 4098, 40960, 45058]),
    (45378, 5, 20, [4352, 32832, 41216, 45376]),
    (46082, 95, 0, [0, 1026, 36864, 37890]),
    (49159, 0, 0, [0, 16388, 32770, 49158])
  ]
  let parts (w : (ℕ × ZMod 110 × ZMod 110 × List ℕ)) : Finset (Finset (ZMod 110)) := (w.2.2.2.map decode).toFinset
  let rowTest (w : (ℕ × ZMod 110 × ZMod 110 × List ℕ)) : Bool :=
    decide (w.2.1 ∈ decode w.1) && decide ((parts w).card = 4) &&
    w.2.2.2.all (fun m => decide (decode m ⊆ (decode w.1).erase w.2.1) &&
      decide ((∑ x ∈ decode m, (x-w.2.1)) = w.2.2.1))
  have rowsVerified : table.all rowTest = true := by
    dsimp only [table, rowTest, parts, decode, entries]
    decide +kernel
  let selectors : List ℕ := List.flatten [
    [118, 69, 105, 69, 115, 105, 69, 69, 116, 96, 71, 96, 96, 71, 71, 112, 69, 112, 107, 69, 69, 68, 96, 96, 68, 68, 12, 12, 12, 12, 12, 12, 12, 12, 12],
    [12, 98, 66, 32, 98, 32, 32, 32, 117, 52, 52, 98, 52, 52, 27, 113, 27, 27, 27, 52, 27, 27, 27, 98, 52, 52, 27, 27, 27, 116, 50, 50, 98, 50, 50],
    [66, 96, 96, 66, 66, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 23, 112, 23, 23, 23, 50, 23, 23, 23, 98, 50, 50, 23, 23, 23, 47, 23, 23, 23, 96],
    [47, 47, 23, 23, 23, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 102, 102, 118, 60, 39, 39, 39, 102, 69, 102, 38, 38, 38, 105, 59, 102, 59, 59, 115, 105],
    [69, 69, 102, 59, 59, 38, 38, 38, 102, 116, 102, 37, 37, 37, 96, 17, 17, 17, 17, 96, 96, 71, 71, 17, 17, 17, 17, 17, 17, 112, 58, 102, 58, 58, 112],
    [107, 69, 69, 102, 58, 58, 37, 37, 37, 96, 96, 68, 68, 17, 17, 17, 17, 17, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 102, 98, 19, 19, 19, 19],
    [66, 102, 102, 66, 66, 98, 32, 32, 32, 19, 19, 19, 19, 19, 19, 117, 102, 36, 36, 36, 52, 98, 52, 52, 19, 19, 19, 19, 19, 19, 113, 27, 27, 27, 102],
    [59, 59, 27, 27, 27, 98, 52, 52, 27, 27, 27, 19, 19, 19, 19, 116, 57, 102, 57, 57, 50, 98, 50, 50, 19, 19, 19, 19, 19, 19, 96, 96, 66, 66, 17],
    [17, 17, 17, 17, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 112, 23, 23, 23, 102, 57, 57, 23, 23, 23, 98, 50, 50, 23, 23, 23, 19, 19, 19, 19],
    [96, 47, 47, 23, 23, 23, 17, 17, 17, 17, 9, 9, 9, 9, 9, 103, 103, 70, 114, 103, 70, 70, 103, 51, 51, 103, 51, 51, 46, 46, 103, 46, 46, 46, 33],
    [33, 33, 101, 46, 46, 33, 33, 33, 103, 30, 49, 30, 30, 30, 26, 96, 26, 26, 26, 49, 26, 26, 26, 96, 49, 49, 26, 26, 26, 65, 93, 93, 65, 65, 49],
    [30, 30, 30, 93, 49, 49, 30, 30, 30, 46, 26, 26, 26, 93, 46, 46, 26, 26, 26, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 62, 28, 98, 28, 28, 28],
    [62, 113, 103, 62, 62, 55, 28, 28, 28, 98, 55, 55, 28, 28, 28, 62, 111, 103, 62, 62, 51, 28, 28, 28, 98, 51, 51, 28, 28, 28, 46, 27, 27, 27, 97],
    [46, 46, 27, 27, 27, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 62, 110, 103, 62, 62, 49, 28, 28, 28, 98, 49, 49, 28, 28, 28, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 43, 23, 23, 23, 93, 43, 43, 23, 23, 23, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 34, 103, 102, 34, 34, 34, 103, 102, 34, 34, 34, 114, 103, 70, 70, 102, 60, 60, 34, 34],
    [34, 103, 102, 34, 34, 34, 51, 103, 51, 51, 20, 20, 20, 20, 20, 20, 46, 103, 46, 46, 102, 46, 46, 34, 34, 34, 101, 46, 46, 33, 33, 33, 20, 20, 20],
    [20, 103, 102, 34, 34, 34, 49, 30, 30, 30, 102, 49, 49, 30, 30, 30, 96, 26, 26, 26, 17, 17, 17, 17, 17, 17, 96, 49, 49, 26, 26, 26, 17, 17, 17],
    [17, 93, 93, 65, 65, 93, 58, 58, 34, 34, 34, 93, 49, 49, 30, 30, 30, 20, 20, 20, 20, 93, 46, 46, 26, 26, 26, 17, 17, 17, 17, 12, 12, 12, 12],
    [12, 62, 102, 34, 34, 34, 98, 28, 28, 28, 19, 19, 19, 19, 19, 19, 113, 103, 62, 62, 16, 16, 16, 16, 16, 16, 98, 55, 55, 28, 28, 28, 16, 16, 16],
    [16, 111, 103, 62, 62, 14, 14, 14, 14, 14, 14, 98, 51, 51, 28, 28, 28, 14, 14, 14, 14, 97, 46, 46, 27, 27, 27, 14, 14, 14, 14, 11, 11, 11, 11],
    [11, 110, 103, 62, 62, 102, 57, 57, 34, 34, 34, 98, 49, 49, 28, 28, 28, 19, 19, 19, 19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 93, 43, 43, 23, 23, 23, 14, 14, 14, 14, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 109, 109, 54, 54, 108, 54, 54, 109, 69, 109, 106, 69, 69],
    [67, 109, 105, 67, 67, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 109, 29, 99, 29, 29, 29, 25, 45, 25, 25, 25, 45, 25, 25, 25, 96, 45, 45, 25, 25],
    [25, 22, 109, 22, 22, 22, 53, 22, 22, 22, 99, 53, 53, 22, 22, 22, 45, 22, 22, 22, 96, 45, 45, 22, 22, 22, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 104, 48, 48, 98, 48, 48, 44, 44, 104, 44, 44, 44, 32, 32, 32, 98, 44, 44, 32, 32, 32, 64, 109, 104, 64, 64, 48, 31, 31, 31, 98, 48, 48, 31],
    [31, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 63, 109, 104, 63, 63, 48, 29, 29, 29, 98, 48, 48, 29],
    [29, 29, 44, 25, 25, 25, 96, 44, 44, 25, 25, 25, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 42, 22, 22, 22, 94, 42, 42, 22, 22, 22, 6, 6, 6],
    [6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 56, 109, 56, 102, 56, 56, 109, 56, 102, 56, 56, 54, 108],
    [54, 54, 102, 54, 54, 39, 39, 39, 109, 56, 102, 56, 56, 109, 106, 69, 69, 102, 56, 56, 38, 38, 38, 109, 105, 67, 67, 18, 18, 18, 18, 18, 18, 10, 10],
    [10, 10, 10, 10, 10, 10, 10, 10, 109, 56, 102, 56, 56, 99, 29, 29, 29, 99, 56, 56, 29, 29, 29, 45, 25, 25, 25, 17, 17, 17, 17, 17, 17, 96, 45],
    [45, 25, 25, 25, 17, 17, 17, 17, 109, 22, 22, 22, 15, 15, 15, 15, 15, 15, 99, 53, 53, 22, 22, 22, 15, 15, 15, 15, 96, 45, 45, 22, 22, 22, 15],
    [15, 15, 15, 10, 10, 10, 10, 10, 104, 56, 35, 35, 35, 48, 98, 48, 48, 19, 19, 19, 19, 19, 19, 44, 104, 44, 44, 102, 44, 44, 35, 35, 35, 98, 44],
    [44, 32, 32, 32, 19, 19, 19, 19, 109, 104, 64, 64, 102, 56, 56, 35, 35, 35, 98, 48, 48, 31, 31, 31, 19, 19, 19, 19, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 109, 104, 63, 63, 102, 56, 56, 35, 35, 35, 98, 48, 48, 29, 29, 29, 19, 19, 19, 19, 96, 44, 44, 25, 25, 25, 17],
    [17, 17, 17, 9, 9, 9, 9, 9, 94, 42, 42, 22, 22, 22, 15, 15, 15, 15, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 61, 61, 109, 103, 61, 61],
    [61, 95, 95, 61, 61, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 109, 21, 21, 21, 51, 21, 21, 21, 100, 51, 51, 21, 21, 21, 46, 21, 21, 21, 95],
    [46, 46, 21, 21, 21, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 103, 40, 40, 40, 29, 29, 29, 99, 40, 40, 29, 29, 29, 40, 25, 25, 25, 95],
    [40, 40, 25, 25, 25, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 21, 21, 21, 93, 40, 40, 21, 21, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 61, 92, 92, 61, 61, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 44, 24, 24, 24, 92],
    [44, 44, 24, 24, 24, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 41, 21, 21, 21, 92, 41, 41, 21, 21, 21, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 61, 56, 34, 34, 34, 109, 103, 61, 61, 102, 56, 56, 34, 34, 34, 95, 95, 61, 61, 95, 56, 56, 34, 34, 34, 8, 8, 8, 8, 8, 8, 8, 8, 8],
    [8, 109, 21, 21, 21, 102, 56, 56, 21, 21, 21, 100, 51, 51, 21, 21, 21, 20, 20, 20, 20, 95, 46, 46, 21, 21, 21, 18, 18, 18, 18, 8, 8, 8, 8],
    [8, 40, 103, 40, 40, 13, 13, 13, 13, 13, 13, 99, 40, 40, 29, 29, 29, 13, 13, 13, 13, 95, 40, 40, 25, 25, 25, 13, 13, 13, 13, 8, 8, 8, 8],
    [8, 93, 40, 40, 21, 21, 21, 13, 13, 13, 13, 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 92, 92, 61, 61, 92, 56, 56, 34, 34, 34, 4, 4, 4],
    [4, 4, 4, 4, 4, 4, 4, 92, 44, 44, 24, 24, 24, 16, 16, 16, 16, 4, 4, 4, 4, 4, 92, 41, 41, 21, 21, 21, 14, 14, 14, 14, 4, 4, 4],
    [4, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 118, 119, 86, 91, 86, 118, 86, 119, 69, 119, 85, 69, 69, 90, 90, 105, 105, 90, 90, 85, 69, 69, 119, 115, 90, 105, 85, 69, 116, 84, 119, 84, 116, 84],
    [76, 76, 76, 96, 76, 76, 76, 71, 71, 76, 96, 76, 96, 76, 71, 89, 89, 119, 112, 89, 89, 84, 69, 69, 119, 112, 89, 107, 84, 69, 76, 76, 68, 68, 76],
    [96, 76, 96, 76, 68, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 119, 78, 78, 78, 98, 78, 66, 113, 119, 66, 66, 78, 32, 32, 32, 78, 98, 78, 32, 32],
    [32, 83, 119, 83, 117, 83, 52, 78, 52, 52, 78, 52, 52, 98, 78, 52, 90, 27, 27, 27, 119, 113, 90, 27, 27, 27, 78, 52, 52, 27, 27, 27, 98, 78, 52],
    [27, 88, 88, 119, 116, 88, 50, 78, 50, 50, 78, 50, 50, 98, 78, 50, 76, 76, 66, 66, 76, 96, 76, 96, 76, 66, 9, 9, 9, 9, 9, 9, 9, 9, 9],
    [9, 88, 23, 23, 23, 119, 112, 88, 23, 23, 23, 78, 50, 50, 23, 23, 23, 98, 78, 50, 23, 76, 47, 47, 23, 23, 23, 96, 76, 47, 23, 9, 9, 9, 9],
    [9, 80, 118, 80, 80, 102, 80, 119, 80, 80, 102, 80, 91, 86, 118, 86, 80, 60, 60, 39, 39, 39, 119, 80, 80, 102, 80, 119, 85, 69, 69, 80, 102, 80, 38],
    [38, 38, 90, 105, 105, 90, 80, 59, 59, 102, 80, 59, 119, 115, 90, 105, 85, 69, 102, 80, 59, 38, 116, 80, 80, 102, 80, 119, 84, 116, 84, 80, 102, 80, 37],
    [37, 37, 76, 76, 96, 76, 17, 17, 17, 17, 17, 17, 76, 96, 76, 96, 76, 71, 17, 17, 17, 17, 89, 119, 112, 89, 80, 58, 58, 102, 80, 58, 119, 112, 89],
    [107, 84, 69, 102, 80, 58, 37, 76, 96, 76, 96, 76, 68, 17, 17, 17, 17, 12, 12, 12, 12, 12, 119, 80, 80, 102, 80, 78, 78, 98, 78, 19, 19, 19, 19],
    [19, 19, 113, 119, 66, 66, 80, 102, 80, 102, 80, 66, 78, 98, 78, 32, 32, 32, 19, 19, 19, 19, 119, 83, 117, 83, 80, 102, 80, 36, 36, 36, 78, 52, 52],
    [98, 78, 52, 19, 19, 19, 19, 119, 113, 90, 27, 27, 27, 102, 80, 59, 27, 98, 78, 52, 27, 19, 88, 119, 116, 88, 80, 57, 57, 102, 80, 57, 78, 50, 50],
    [98, 78, 50, 19, 19, 19, 19, 76, 96, 76, 96, 76, 66, 17, 17, 17, 17, 9, 9, 9, 9, 9, 119, 112, 88, 23, 23, 23, 102, 80, 57, 23, 98, 78, 50],
    [23, 19, 96, 76, 47, 23, 17, 9, 81, 81, 114, 81, 103, 81, 81, 119, 81, 103, 81, 91, 81, 70, 70, 119, 114, 91, 103, 81, 70, 81, 119, 81, 103, 81, 51],
    [79, 51, 51, 79, 51, 51, 103, 79, 51, 46, 81, 46, 46, 119, 46, 46, 103, 81, 46, 79, 46, 46, 33, 33, 33, 101, 79, 46, 33, 81, 119, 81, 103, 81, 49],
    [30, 30, 30, 119, 49, 49, 30, 30, 30, 76, 26, 26, 26, 76, 96, 76, 26, 26, 26, 76, 49, 49, 26, 26, 26, 96, 76, 49, 26, 89, 81, 65, 65, 93, 93],
    [89, 93, 81, 65, 79, 49, 49, 30, 30, 30, 93, 79, 49, 30, 76, 46, 46, 26, 26, 26, 93, 76, 46, 26, 12, 12, 12, 12, 12, 62, 119, 81, 62, 62, 78],
    [28, 28, 28, 78, 98, 78, 28, 28, 28, 75, 75, 62, 62, 75, 113, 75, 103, 75, 62, 75, 55, 55, 28, 28, 28, 98, 75, 55, 28, 73, 73, 62, 62, 73, 111],
    [73, 103, 73, 62, 73, 51, 51, 28, 28, 28, 98, 73, 51, 28, 73, 46, 46, 27, 27, 27, 97, 73, 46, 27, 11, 11, 11, 11, 11, 88, 81, 62, 62, 119, 110],
    [88, 103, 81, 62, 78, 49, 49, 28, 28, 28, 98, 78, 49, 28, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 73, 43, 43, 23, 23, 23],
    [93, 73, 43, 23, 7, 7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 81, 80, 34, 34, 34, 114, 81, 103, 81, 80, 102, 80, 34, 34, 34, 119, 81, 103, 81, 80],
    [102, 80, 34, 34, 34, 119, 114, 91, 103, 81, 70, 102, 80, 60, 34, 119, 81, 103, 81, 80, 102, 80, 34, 34, 34, 79, 51, 51, 103, 79, 51, 20, 20, 20, 20],
    [119, 46, 46, 103, 81, 46, 102, 80, 46, 34, 101, 79, 46, 33, 20, 119, 81, 103, 81, 80, 102, 80, 34, 34, 34, 119, 49, 49, 30, 30, 30, 102, 80, 49, 30],
    [76, 96, 76, 26, 26, 26, 17, 17, 17, 17, 96, 76, 49, 26, 17, 93, 93, 89, 93, 81, 65, 93, 80, 58, 34, 93, 79, 49, 30, 20, 93, 76, 46, 26, 17],
    [12, 119, 81, 62, 62, 80, 102, 80, 34, 34, 34, 78, 98, 78, 28, 28, 28, 19, 19, 19, 19, 75, 113, 75, 103, 75, 62, 16, 16, 16, 16, 98, 75, 55, 28],
    [16, 73, 111, 73, 103, 73, 62, 14, 14, 14, 14, 98, 73, 51, 28, 14, 97, 73, 46, 27, 14, 11, 119, 110, 88, 103, 81, 62, 102, 80, 57, 34, 98, 78, 49],
    [28, 19, 1, 1, 1, 1, 1, 1, 93, 73, 43, 23, 14, 7, 1, 87, 87, 87, 119, 109, 87, 87, 87, 119, 109, 87, 54, 86, 54, 54, 119, 54, 54, 108, 86],
    [54, 87, 87, 119, 109, 87, 87, 85, 69, 69, 119, 109, 87, 106, 85, 69, 77, 77, 67, 67, 77, 109, 77, 105, 77, 67, 10, 10, 10, 10, 10, 10, 10, 10, 10],
    [10, 87, 87, 119, 109, 87, 87, 29, 29, 29, 99, 99, 87, 29, 29, 29, 45, 25, 25, 25, 76, 45, 45, 25, 25, 25, 76, 45, 45, 25, 25, 25, 96, 76, 45],
    [25, 74, 22, 22, 22, 74, 109, 74, 22, 22, 22, 74, 53, 53, 22, 22, 22, 99, 74, 53, 22, 74, 45, 45, 22, 22, 22, 96, 74, 45, 22, 10, 10, 10, 10],
    [10, 82, 87, 82, 104, 82, 48, 78, 48, 48, 78, 48, 48, 98, 78, 48, 44, 82, 44, 44, 119, 44, 44, 104, 82, 44, 78, 44, 44, 32, 32, 32, 98, 78, 44],
    [32, 87, 82, 64, 64, 119, 109, 87, 104, 82, 64, 78, 48, 48, 31, 31, 31, 98, 78, 48, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 87, 82, 63, 63, 119, 109, 87, 104, 82, 63, 78, 48, 48, 29, 29, 29, 98, 78, 48, 29, 76, 44, 44, 25, 25, 25, 96, 76, 44, 25, 9, 9, 9, 9],
    [9, 74, 42, 42, 22, 22, 22, 94, 74, 42, 22, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 87, 56, 80, 56, 56, 87, 119, 109, 87, 80, 56, 56, 102],
    [80, 56, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 119, 54, 54, 108, 86, 54, 102, 80, 54, 39, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 119, 109, 87],
    [106, 85, 69, 102, 80, 56, 38, 77, 109, 77, 105, 77, 67, 18, 18, 18, 18, 10, 10, 10, 10, 10, 87, 119, 109, 87, 80, 56, 56, 102, 80, 56, 99, 99, 87],
    [29, 29, 29, 99, 80, 56, 29, 76, 45, 45, 25, 25, 25, 17, 17, 17, 17, 96, 76, 45, 25, 17, 74, 109, 74, 22, 22, 22, 15, 15, 15, 15, 99, 74, 53],
    [22, 15, 96, 74, 45, 22, 15, 10, 87, 82, 104, 82, 80, 56, 56, 35, 35, 35, 78, 48, 48, 98, 78, 48, 19, 19, 19, 19, 119, 44, 44, 104, 82, 44, 102],
    [80, 44, 35, 98, 78, 44, 32, 19, 119, 109, 87, 104, 82, 64, 102, 80, 56, 35, 98, 78, 48, 31, 19, 2, 2, 2, 2, 2, 2, 119, 109, 87, 104, 82, 63],
    [102, 80, 56, 35, 98, 78, 48, 29, 19, 96, 76, 44, 25, 17, 9, 94, 74, 42, 22, 15, 6, 2, 61, 87, 81, 61, 61, 87, 81, 61, 61, 119, 109, 87, 103],
    [81, 61, 87, 81, 61, 61, 95, 95, 87, 95, 81, 61, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 87, 21, 21, 21, 119, 109, 87, 21, 21, 21, 79, 51, 51],
    [21, 21, 21, 100, 79, 51, 21, 77, 46, 46, 21, 21, 21, 95, 77, 46, 21, 8, 8, 8, 8, 8, 40, 72, 40, 40, 72, 40, 40, 103, 72, 40, 72, 40, 40],
    [29, 29, 29, 99, 72, 40, 29, 72, 40, 40, 25, 25, 25, 95, 72, 40, 25, 8, 8, 8, 8, 8, 72, 40, 40, 21, 21, 21, 93, 72, 40, 21, 5, 5, 5],
    [5, 5, 3, 3, 3, 3, 3, 3, 87, 81, 61, 61, 92, 92, 87, 92, 81, 61, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 75, 44, 44, 24, 24, 24, 92],
    [75, 44, 24, 4, 4, 4, 4, 4, 73, 41, 41, 21, 21, 21, 92, 73, 41, 21, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87, 81, 61, 61, 80, 56, 56, 34, 34, 34, 119, 109, 87],
    [103, 81, 61, 102, 80, 56, 34, 95, 95, 87, 95, 81, 61, 95, 80, 56, 34, 8, 8, 8, 8, 8, 119, 109, 87, 21, 21, 21, 102, 80, 56, 21, 100, 79, 51],
    [21, 20, 95, 77, 46, 21, 18, 8, 72, 40, 40, 103, 72, 40, 13, 13, 13, 13, 99, 72, 40, 29, 13, 95, 72, 40, 25, 13, 8, 93, 72, 40, 21, 13, 5],
    [3, 92, 92, 87, 92, 81, 61, 92, 80, 56, 34, 4, 4, 4, 4, 4, 92, 75, 44, 24, 16, 4, 92, 73, 41, 21, 14, 4, 2, 0, 0, 0, 0, 0, 0],
    [0, 0]
  ]
  let choice (t : List ℕ × ℕ) : Bool :=
    match table[t.2]? with
    | some w => (profile t.1 &&& w.1) == w.1
    | none => false
  have selected : ((pool.sublistsLen 7).zip selectors).all choice = true := by
    dsimp only [pool, entries, selectors, choice, table, profile]
    decide +kernel
  have lens : (pool.sublistsLen 7).length ≤ selectors.length := by
    rw [List.length_sublistsLen]
    dsimp only [pool, entries, selectors]
    decide +kernel
  have hm : l ∈ ((pool.sublistsLen 7).zip selectors).map Prod.fst := by
    rwa [List.map_fst_zip lens]
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have chosen := List.all_eq_true.mp selected t ht
  cases eqw : table[t.2]? with
  | none => simp [choice, eqw] at chosen
  | some w =>
    have mask : (profile l &&& w.1) = w.1 := by
      simpa only [choice, eqw, he, beq_iff_eq] using chosen
    have supportP := (decode_mono mask).trans hP
    have ok := List.all_eq_true.mp rowsVerified w (List.mem_of_getElem? eqw)
    simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨w.2.1, supportP ok.1.1, w.2.2.1, ?_⟩
    have enough : (parts w).card ≤ ((P.erase w.2.1).powerset.filter
        (fun S => (∑ x ∈ S, (x-w.2.1)) = w.2.2.1)).card := by
      apply Finset.card_le_card
      intro S hS
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      have good := List.all_eq_true.mp ok.2 m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at good
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (good.1.trans (Finset.erase_subset_erase w.2.1 supportP)), good.2⟩
    have four := ok.1.2
    omega


private theorem axis_values : ∀ z : ZMod 110,
    z.val % 2 = 1 → (z.val % 5 = 0 ∨ z.val % 11 = 0) → z ∈ ({0,5,11,15,25,33,35,45,55,65,75,77,85,95,99,105} : Finset (ZMod 110)) := by decide +kernel

/-- Six points lie in the zero class modulo three, including both anchors. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 330), A.card = 9 → (0 : ZMod 330) ∈ A → (3 : ZMod 330) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 330)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (A.filter fun x => x.val % 2 = 0).card ≤ 4 →
    (∀ z ∈ A, z ≠ 0 → z ≠ 3 →
      (∀ w ∈ A, w ≠ 0 → w ≠ 3 → z.val ≤ w.val) →
      ∀ t ∈ A, t.val % 2 = 0 → ∀ s ∈ A, ∀ y ∈ A, y ≠ t → y ≠ s →
        ∀ u : (ZMod 330)ˣ, (u : ZMod 330) * (s-t) = 3 →
          z.val ≤ ((u : ZMod 330) * (y-t)).val) →
    (∀ p ∈ ([(110,1), (30,2), (55,2), (15,3), (22,3), (11,4), (3,6)] : List (ℕ × ℕ)), ∀ r : ℕ,
      (A.filter fun x => x.val % p.1 = r).card ≤ p.2) →
    (A.filter fun x => x.val % 3 ≠ 0).card = 3 →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
      S ≠ T ∧ (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

/-- At least four points lie outside the zero class modulo three. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 330), A.card = 9 → (0 : ZMod 330) ∈ A → (3 : ZMod 330) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 330)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    (A.filter fun x => x.val % 2 = 0).card ≤ 4 →
    (∀ z ∈ A, z ≠ 0 → z ≠ 3 →
      (∀ w ∈ A, w ≠ 0 → w ≠ 3 → z.val ≤ w.val) →
      ∀ t ∈ A, t.val % 2 = 0 → ∀ s ∈ A, ∀ y ∈ A, y ≠ t → y ≠ s →
        ∀ u : (ZMod 330)ˣ, (u : ZMod 330) * (s-t) = 3 →
          z.val ≤ ((u : ZMod 330) * (y-t)).val) →
    (∀ p ∈ ([(110,1), (30,2), (55,2), (15,3), (22,3), (11,4), (3,6)] : List (ℕ × ℕ)), ∀ r : ℕ,
      (A.filter fun x => x.val % p.1 = r).card ≤ p.2) →
    4 ≤ (A.filter fun x => x.val % 3 ≠ 0).card →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
      S ≠ T ∧ (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro three many

  let centeredSum (a : (ZMod 330)) (S : Finset (ZMod 330)) : (ZMod 330) := ∑ x ∈ S, (x - a)

  let Collision (A : Finset (ZMod 330)) : Prop :=
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
      S ≠ T ∧ centeredSum a S = centeredSum a T

  let Bad (A : Finset (ZMod 330)) : Prop :=
    A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set (ZMod 330)) = ⊤ ∧
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

  let CapacityViolation (A : Finset (ZMod 330)) : Prop :=
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
      330 / d < ((A.erase a).powerset.filter fun S => (centeredSum a S).val % d = r).card

  have collision_violation {A : Finset (ZMod 330)} (h : Collision A) : CapacityViolation A := by
    rcases h with ⟨a, ha, s, hs, t, ht, hne, heq⟩
    refine ⟨a, ha, 330, by decide, by decide, (centeredSum a s).val, (centeredSum a s).val_lt, ?_⟩
    have hs' : s ∈ (A.erase a).powerset.filter
        (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
        Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
    have ht' : t ∈ (A.erase a).powerset.filter
        (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,
        by rw [← heq]; exact Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
    exact Finset.one_lt_card.mpr ⟨s, hs', t, ht', hne⟩

  have violation_collision {A : Finset (ZMod 330)} (h : CapacityViolation A) : Collision A := by
    rcases h with ⟨a, ha, d, hd, hdvd, r, _, hcount⟩
    let bucket := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
    let quotient := fun S : Finset (ZMod 330) => (centeredSum a S).val / d
    have hlarge : (Finset.range (330 / d)).card < bucket.card := by
      simpa only [Finset.card_range] using hcount
    have hmaps : Set.MapsTo quotient (bucket : Set (Finset (ZMod 330)))
        (Finset.range (330 / d) : Set ℕ) := by
      intro S _
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.div_mul_cancel hdvd]
      exact (centeredSum a S).val_lt
    obtain ⟨S, hS, T, hT, hne, hq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlarge hmaps
    obtain ⟨hsubS, hresS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsubT, hresT⟩ := Finset.mem_filter.mp hT
    refine ⟨a, ha, S, Finset.mem_powerset.mp hsubS, T, Finset.mem_powerset.mp hsubT, hne, ?_⟩
    apply ZMod.val_injective 330
    change (centeredSum a S).val / d = (centeredSum a T).val / d at hq
    calc
      (centeredSum a S).val = (centeredSum a S).val % d + d * ((centeredSum a S).val / d) :=
        (Nat.mod_add_div _ _).symm
      _ = (centeredSum a T).val % d + d * ((centeredSum a T).val / d) := by rw [hresS, hresT, hq]
      _ = (centeredSum a T).val := Nat.mod_add_div _ _

  let parityMap : (ZMod 330) →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 330) (ZMod 2)

  have val_parityMap (x : (ZMod 330)) : (parityMap x).val = x.val % 2 := by
    dsimp only [parityMap]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

  have unit_center_even_iff (u : (ZMod 330)ˣ) (x t : (ZMod 330)) :
      ((u : (ZMod 330)) * (x-t)).val % 2 = 0 ↔ x.val % 2 = t.val % 2 := by
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hu : parityMap (u : (ZMod 330)) = 1 :=
      (h01 _).resolve_left (u.isUnit.map parityMap).ne_zero
    rw [← val_parityMap, ← val_parityMap, ← val_parityMap, map_mul, map_sub, hu, one_mul]
    change (parityMap x - parityMap t).val = (0 : ZMod 2).val ↔ _
    rw [(ZMod.val_injective 2).eq_iff, (ZMod.val_injective 2).eq_iff, sub_eq_zero]

  have exists_minority_pivot {A : Finset (ZMod 330)} (hA : Bad A) :
      ∃ t ∈ A, ∃ s ∈ A, t.val % 2 ≠ s.val % 2 ∧
        (A.filter fun x => x.val % 2 = t.val % 2).card ≤ 4 := by
    obtain ⟨hcard, hz, hgen, _, _⟩ := hA
    obtain ⟨b, hb, hodd⟩ : ∃ b ∈ A, b.val % 2 ≠ 0 := by
      by_contra! hall
      have hsub : AddSubgroup.closure (A : Set (ZMod 330)) ≤ parityMap.toAddMonoidHom.ker := by
        apply (AddSubgroup.closure_le _).mpr
        intro x hx
        change parityMap x = 0
        apply ZMod.val_injective 2
        rw [val_parityMap, hall x hx]
        rfl
      rw [hgen] at hsub
      have hone := hsub (show (1 : (ZMod 330)) ∈ (⊤ : AddSubgroup (ZMod 330)) from trivial)
      change parityMap 1 = 0 at hone
      simp at hone
    have hzero : (0 : (ZMod 330)).val % 2 = 0 := by decide
    by_cases hsmall : (A.filter fun x => x.val % 2 = 0).card ≤ 4
    · exact ⟨0, hz, b, hb, by omega, by simpa only [hzero] using hsmall⟩
    · have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
      have heq : (A.filter fun x => x.val % 2 = b.val % 2) =
          A.filter fun x => ¬ x.val % 2 = 0 := by
        ext x
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro _
        omega
      exact ⟨b, hb, 0, hz, by omega, by rw [heq]; omega⟩

  let affineEquiv (u : (ZMod 330)ˣ) (t : (ZMod 330)) : (ZMod 330) ≃ (ZMod 330) := {
    toFun x := (u : (ZMod 330)) * (x - t)
    invFun y := (↑u⁻¹ : (ZMod 330)) * y + t
    left_inv x := by simp [← mul_assoc]
    right_inv y := by simp [← mul_assoc] }

  have collision_map_of_difference (e : (ZMod 330) ≃ (ZMod 330)) (m : (ZMod 330))
      (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset (ZMod 330)} (h : Collision A) :
      Collision (A.map e.toEmbedding) := by
    obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
    have center (X : Finset (ZMod 330)) :
        centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
      simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
    refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
      T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · rw [center, center, hs]

  have affine_collision_iff (u : (ZMod 330)ˣ) (t : (ZMod 330)) (A : Finset (ZMod 330)) :
      Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
    let e := affineEquiv u t
    constructor
    · intro h
      have he (x a : (ZMod 330)) : e.symm x - e.symm a = (↑u⁻¹ : (ZMod 330)) * (x-a) := by
        change _ * x + t - (_ * a + t) = _; ring
      have back := collision_map_of_difference e.symm _ he h
      have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
        ext x
        simp
      rwa [restore] at back
    · apply collision_map_of_difference e (u : (ZMod 330))
      intro x a
      change _ * (x-t) - _ * (a-t) = _; ring

  have bad_affine {A : Finset (ZMod 330)} (hA : Bad A) (u : (ZMod 330)ˣ) {t : (ZMod 330)} (ht : t ∈ A) :
      Bad (A.map (affineEquiv u t).toEmbedding) := by
    obtain ⟨hcard, hzero, hgen, hnon, hdis⟩ := hA
    let e := affineEquiv u t
    refine ⟨by rwa [Finset.card_map], ?_, ?_, ?_, fun h => hdis ((affine_collision_iff u t A).mp h)⟩
    · exact Finset.mem_map.mpr ⟨t, ht, by simp [affineEquiv]⟩
    · have same : A.map (affineEquiv u t).toEmbedding =
          A.image (fun x : (ZMod 330) => (u : (ZMod 330)) * (x-t)) := by
        ext z
        rw [Finset.mem_map, Finset.mem_image]
        constructor <;> rintro ⟨x, hx, eq⟩ <;> exact ⟨x, hx, eq⟩
      rw [same]
      exact affine_generation A u t hzero hgen
    · intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
      change IsUnit ((u : (ZMod 330)) * (y-t) - u * (x-t)) at hab
      rw [show (u : (ZMod 330)) * (y-t) - u * (x-t) = u*(y-x) by ring] at hab
      exact hnon x hx y hy (isUnit_of_mul_isUnit_right hab)



  let CrossGcdMin (A : Finset (ZMod 330)) (g : ℕ) : Prop :=
    ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y-x).val.gcd 330

  have affine_same_parity_count (A : Finset (ZMod 330)) (u : (ZMod 330)ˣ) (t : (ZMod 330)) :
      ((A.map (affineEquiv u t).toEmbedding).filter fun x => x.val % 2 = 0).card =
        (A.filter fun x => x.val % 2 = t.val % 2).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext x
    simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
    exact and_congr_right fun _ => unit_center_even_iff u x t

  have affine_cross_from_pivot {A : Finset (ZMod 330)} {g : ℕ} (u : (ZMod 330)ˣ) (t : (ZMod 330))
      (least : ∀ x ∈ A, x.val % 2 = t.val % 2 →
        ∀ y ∈ A, y.val % 2 ≠ t.val % 2 → g ≤ (y-x).val.gcd 330) :
      CrossGcdMin (A.map (affineEquiv u t).toEmbedding) g := by
    intro a ha hea b hb hob
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    change ((u : (ZMod 330)) * (x-t)).val % 2 = 0 at hea
    change ((u : (ZMod 330)) * (y-t)).val % 2 = 1 at hob
    have hxp := (unit_center_even_iff u x t).mp hea
    have hyp : y.val % 2 ≠ t.val % 2 := fun h => by
      have := (unit_center_even_iff u y t).mpr h
      omega
    change g ≤ ((u : (ZMod 330)) * (y-t) - u * (x-t)).val.gcd 330
    rw [show (u : (ZMod 330)) * (y-t) - u * (x-t) = u * (y-x) by ring, gcd_val_unit_mul]
    exact least x hx hxp y hy hyp

  have exists_normalized_bad_global_min {A : Finset (ZMod 330)} (hA : Bad A) :
      ∃ B : Finset (ZMod 330), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
        ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : (ZMod 330)) ∈ B ∧
          CrossGcdMin B g := by
    obtain ⟨p, hp, q, hq, hop, hsmall⟩ := exists_minority_pivot hA
    let small := A.filter fun x => x.val % 2 = p.val % 2
    let other := A.filter fun y => y.val % 2 ≠ p.val % 2
    let pairs := small ×ˢ other
    have hne : pairs.Nonempty := ⟨(p,q), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_filter.mpr ⟨hq, hop.symm⟩⟩⟩
    obtain ⟨⟨t,s⟩, hpair, hleast⟩ :=
      Finset.exists_min_image pairs (fun z : (ZMod 330) × (ZMod 330) => (z.2-z.1).val.gcd 330) hne
    obtain ⟨htSmall, hsOther⟩ := Finset.mem_product.mp hpair
    obtain ⟨ht, htp⟩ := Finset.mem_filter.mp htSmall
    obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hsOther
    have hodd : Odd (s-t).val := by
      have hneven : (s-t).val % 2 ≠ 0 := fun he => by
        have hst := (unit_center_even_iff 1 s t).mp (by simpa using he)
        exact hsp (hst.trans htp)
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
    refine ⟨A.map (affineEquiv u t).toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
      odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
    · rwa [affine_same_parity_count, htp]
    · apply affine_cross_from_pivot
      intro x hx hxp y hy hyp
      apply hleast (x,y)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxp.trans htp⟩,
        Finset.mem_filter.mpr ⟨hy, fun h => hyp (h.trans htp.symm)⟩⟩

  have class_bound {B : Finset (ZMod 330)} (hB : Bad B) (d r t : ℕ)
      (hd : 0 < d) (hdiv : d ∣ 330) (hn : d * ((330 / d) / 2 ^ t) < 2 ^ (8-t)) :
      (B.filter fun x => x.val % d = r).card ≤ t := by
    by_contra! hm
    have overflow := prefix_overflow_330 B B d r t hB.1 (fun _ h => h) hd hdiv hm hn
    exact hB.2.2.2.2 (violation_collision overflow)
  have grid_mod55_le_two {B : Finset (ZMod 330)} (hB : Bad B) (r : ℕ) :
      (B.filter fun x => x.val % 55 = r).card ≤ 2 :=
    class_bound hB 55 r 2 (by decide) (by decide) (by decide)
  have grid_mod110_le_one {B : Finset (ZMod 330)} (hB : Bad B) (r : ℕ) :
      (B.filter fun x => x.val % 110 = r).card ≤ 1 :=
    class_bound hB 110 r 1 (by decide) (by decide) (by decide)

  have grid_same_mod110_eq {B : Finset (ZMod 330)} (hB : Bad B) {x y : (ZMod 330)}
      (hx : x ∈ B) (hy : y ∈ B) (h : x.val % 110 = y.val % 110) : x = y :=
    Finset.card_le_one.mp (grid_mod110_le_one hB (y.val % 110)) x
      (Finset.mem_filter.mpr ⟨hx, h⟩) y (Finset.mem_filter.mpr ⟨hy, rfl⟩)

  have grid_cell_le_two {B O : Finset (ZMod 330)} (hB : Bad B) (hO : O ⊆ B) (r c : ℕ) :
      (O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c).card ≤ 2 := by
    let cell := O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c
    change cell.card ≤ 2
    obtain he | ⟨a, ha⟩ := cell.eq_empty_or_nonempty
    · simp [he]
    obtain ⟨_, ha5, ha11⟩ := Finset.mem_filter.mp ha
    apply le_trans (Finset.card_le_card ?_) (grid_mod55_le_two hB (a.val % 55))
    intro x hx
    obtain ⟨hxO, hx5, hx11⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hO hxO, ?_⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul (m := 5) (n := 11) (by decide)).mp
      ⟨hx5.trans ha5.symm, hx11.trans ha11.symm⟩

  have cross_grid_even_singleton {B : Finset (ZMod 330)} {g : ℕ} (hB : Bad B)
      (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
      (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
      B.filter (fun x => x.val % 2 = 0) = {0} := by
    classical
    let E := B.filter fun x => x.val % 2 = 0
    let O := B.filter fun x => x.val % 2 = 1
    have e0 : (0 : (ZMod 330)) ∈ E := Finset.mem_filter.mpr ⟨hB.2.1, by decide⟩
    have hmany : 4 < O.card := by
      have := parity_split B
      have := hB.1
      dsimp [O]
      omega
    have hcross (x) (hx : x ∈ E) (y) (hy : y ∈ O) :
        x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, ho⟩ := Finset.mem_filter.mp hy
      exact grid_cross_agree x y (by omega) (hg.trans (hmin x hx he y hy ho))
    have parts (x : (ZMod 330)) (hx : x ∈ B) : x ∈ E ∨ x ∈ O := by
      by_cases he : x.val % 2 = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, he⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    change E = {0}
    ext b
    rw [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hn
      obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
      have diff : (0 : (ZMod 330)).val % 5 ≠ b.val % 5 ∨ (0 : (ZMod 330)).val % 11 ≠ b.val % 11 := by
        by_contra! heq
        apply hn
        exact grid_same_mod110_eq hB hbB hB.2.1 (grid_same_110 b 0 (by simpa using hbe)
          heq.1.symm heq.2.symm)
      obtain row | column := cross_grid_axis_of_pair (fun x : (ZMod 330) => x.val % 5)
        (fun x : (ZMod 330) => x.val % 11) hmany
        (grid_cell_le_two hB (Finset.filter_subset _ B)) hcross e0 hb diff
      · apply not_all_same_mod_of_generation (B := B) (d := 5) (c := (0 : (ZMod 330)).val % 5)
          (by decide) (by decide) hB.2.1 hB.2.2.1
        intro x hx
        exact (parts x hx).elim (row.1 x) (row.2 x)
      · apply not_all_same_mod_of_generation (B := B) (d := 11) (c := (0 : (ZMod 330)).val % 11)
          (by decide) (by decide) hB.2.1 hB.2.2.1
        intro x hx
        exact (parts x hx).elim (column.1 x) (column.2 x)
    · rintro rfl
      exact e0

  have cross_grid_eight_odds {B : Finset (ZMod 330)} {g : ℕ} (hB : Bad B)
      (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
      (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
      (B.filter fun x => x.val % 2 = 1).card = 8 := by
    have hsplit := parity_split B
    rw [cross_grid_even_singleton hB hEven hmin hg, Finset.card_singleton, hB.1] at hsplit
    omega



  have crossGcdMin_recenter {B : Finset (ZMod 330)} {g : ℕ} (h : CrossGcdMin B g)
      (u : (ZMod 330)ˣ) {t : (ZMod 330)} (ht : t.val % 2 = 0) :
      CrossGcdMin (B.map (affineEquiv u t).toEmbedding) g := by
    apply affine_cross_from_pivot
    intro x hx he y hy ho
    rw [ht] at he ho
    exact h x hx he y hy (by omega)

  have normalized_recenter_even {B : Finset (ZMod 330)} {g : ℕ} {s t : (ZMod 330)} {u : (ZMod 330)ˣ}
      (hB : Bad B) (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
      (hmin : CrossGcdMin B g) (ht : t ∈ B) (htEven : t.val % 2 = 0)
      (hs : s ∈ B) (hu : (u : (ZMod 330)) * (s-t) = (g : (ZMod 330))) :
      let B' := B.map (affineEquiv u t).toEmbedding
      Bad B' ∧ (B'.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (g : (ZMod 330)) ∈ B' ∧
        CrossGcdMin B' g := by
    dsimp only
    refine ⟨bad_affine hB u ht, ?_, Finset.mem_map.mpr ⟨s, hs, hu⟩,
      crossGcdMin_recenter hmin u htEven⟩
    rwa [affine_same_parity_count, htEven]

  let AffineExchangeAtFirst (g : ℕ) (B : Finset (ZMod 330)) : Prop :=
    ∀ z ∈ B, z ≠ 0 → z ≠ (g : (ZMod 330)) →
      (∀ w ∈ B, w ≠ 0 → w ≠ (g : (ZMod 330)) → z.val ≤ w.val) →
      ∀ t ∈ B, t.val % 2 = 0 → ∀ s ∈ B, ∀ y ∈ B, y ≠ t → y ≠ s →
        ∀ u : (ZMod 330)ˣ, (u : (ZMod 330)) * (s-t) = (g : (ZMod 330)) → z.val ≤ ((u : (ZMod 330)) * (y-t)).val

  have affine_exchange_normalized_bad {g : ℕ} {A : Finset (ZMod 330)} (ha : Bad A)
      (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (hg : (g : (ZMod 330)) ∈ A)
      (hm : CrossGcdMin A g) :
      ∃ B : Finset (ZMod 330), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
        (g : (ZMod 330)) ∈ B ∧ CrossGcdMin B g ∧ AffineExchangeAtFirst g B := by
    classical
    let P (n : ℕ) := ∃ (C : Finset (ZMod 330)) (v : (ZMod 330)), Bad C ∧
      (C.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (g : (ZMod 330)) ∈ C ∧ CrossGcdMin C g ∧
      v ∈ C ∧ v ≠ 0 ∧ v ≠ (g : (ZMod 330)) ∧ v.val = n
    have nonseed : ∃ v ∈ A, v ≠ 0 ∧ v ≠ (g : (ZMod 330)) := by
      by_contra! h
      have sub : A ⊆ ({0, (g : (ZMod 330))} : Finset (ZMod 330)) := by
        intro v hv
        by_cases hz : v = 0
        · simp [hz]
        · simp [h v hv hz]
      have card := Finset.card_le_card sub
      have pair : ({0, (g : (ZMod 330))} : Finset (ZMod 330)).card ≤ 2 := by
        calc _ ≤ ({(g : (ZMod 330))} : Finset (ZMod 330)).card + 1 := Finset.card_insert_le _ _
             _ = 2 := by simp
      have := ha.1
      omega
    obtain ⟨v, hv, hv0, hvg⟩ := nonseed
    have hP : ∃ n, P n := ⟨v.val, A, v, ha, he, hg, hm, hv, hv0, hvg, rfl⟩
    obtain ⟨B, w, hb, heB, hgB, hmB, hw, hw0, hwg, hwval⟩ := Nat.find_spec hP
    refine ⟨B, hb, heB, hgB, hmB, ?_⟩
    intro z _ _ _ hleast t ht htEven s hs y hy hyt hys u hu
    let e := affineEquiv u t
    obtain ⟨bad', even', seed', min'⟩ := normalized_recenter_even hb heB hmB ht htEven hs hu
    have et : e t = 0 := by simp [e, affineEquiv]
    have es : e s = (g : (ZMod 330)) := hu
    have hzw := hleast w hw hw0 hwg
    rw [hwval] at hzw
    apply hzw.trans (Nat.find_min' hP ?_)
    exact ⟨B.map e.toEmbedding, e y, bad', even', seed', min', Finset.mem_map_of_mem _ hy,
      fun h => hyt (e.injective (h.trans et.symm)), fun h => hys (e.injective (h.trans es.symm)), rfl⟩

  let axisProj : ZMod 330 →+* ZMod 110 := ZMod.castHom (by decide : 110 ∣ 330) _
  have axisProj_val (z : ZMod 330) : (axisProj z).val = z.val % 110 := by
    dsimp only [axisProj]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  let axisCentered (a : ZMod 110) (S : Finset (ZMod 110)) : ZMod 110 := ∑ x ∈ S, (x-a)
  have axis_fiber_le_three {A : Finset (ZMod 330)} (hA : Bad A) {a : ZMod 110}
      (ha : a ∈ A.image axisProj) (r : ZMod 110) :
      (((A.image axisProj).erase a).powerset.filter fun S => axisCentered a S = r).card ≤ 3 := by
    classical
    let pick (y : ZMod 110) : (ZMod 330) :=
      if hy : y ∈ A.image axisProj then Classical.choose (Finset.mem_image.mp hy) else 0
    have hp {y : ZMod 110} (hy : y ∈ A.image axisProj) :
        pick y ∈ A ∧ axisProj (pick y) = y := by
      simp only [pick, dif_pos hy]
      exact Classical.choose_spec (Finset.mem_image.mp hy)
    let bucket := (A.erase (pick a)).powerset.filter fun T =>
      (centeredSum (pick a) T).val % 110 = r.val
    have bound : bucket.card ≤ 3 := by
      by_contra! hb
      exact hA.2.2.2.2 (violation_collision ⟨pick a, (hp ha).1, 110, by decide,
        by decide, r.val, r.val_lt, hb⟩)
    apply le_trans _ bound
    apply Finset.card_le_card_of_surjOn (fun T : Finset (ZMod 330) => T.image axisProj)
    intro S hS
    obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hS
    have hsub := Finset.mem_powerset.mp hs
    have hm {x : ZMod 110} (hx : x ∈ S) : x ∈ A.image axisProj :=
      (Finset.mem_erase.mp (hsub hx)).2
    let T := S.image pick
    have recover : T.image axisProj = S := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rwa [(hp (hm hx)).2]
      · intro hy
        exact Finset.mem_image.mpr ⟨pick y, Finset.mem_image_of_mem _ hy, (hp (hm hy)).2⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, recover⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_erase.mpr ⟨?_, (hp (hm hx)).1⟩
      intro he
      exact (Finset.mem_erase.mp (hsub hx)).1
        (((hp (hm hx)).2.symm.trans (congrArg axisProj he)).trans (hp ha).2)
    · have hsum : axisProj (centeredSum (pick a) T) = axisCentered a S := by
        dsimp only [centeredSum, axisCentered]
        rw [map_sum]
        change (∑ x ∈ S.image pick, axisProj (x-pick a)) = _
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro x hx
          rw [map_sub, (hp (hm hx)).2, (hp ha).2]
        · intro x hx y hy heq
          exact ((hp (hm hx)).2.symm.trans (congrArg axisProj heq)).trans (hp (hm hy)).2
      rw [← axisProj_val, hsum, hr]
  have exclude_five {B : Finset (ZMod 330)} (hB : Bad B)
      (heven : (B.filter fun z => z.val % 2 = 0).card ≤ 4)
      (h5 : (5 : ZMod 330) ∈ B) (hcross : CrossGcdMin B 5) : False := by
    have only_even := cross_grid_even_singleton hB heven hcross (by decide)
    have support : B.image axisProj ⊆ ({0,5,11,15,25,33,35,45,55,65,75,77,85,95,99,105} : Finset (ZMod 110)) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      by_cases he : x.val % 2 = 0
      · have hm : x ∈ B.filter (fun t => t.val % 2 = 0) := Finset.mem_filter.mpr ⟨hx, he⟩
        rw [only_even, Finset.mem_singleton] at hm
        rw [hm, map_zero]
        decide
      · have ho : x.val % 2 = 1 := by omega
        have coords := grid_cross_agree 0 x (by change 0 % 2 ≠ x.val % 2; omega)
          (hcross 0 hB.2.1 (by decide) x hx ho)
        apply axis_values
        · rwa [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 110)]
        · rw [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 110),
            Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 110)]
          exact coords.imp Eq.symm Eq.symm
    have zero : (0 : ZMod 110) ∈ B.image axisProj :=
      Finset.mem_image.mpr ⟨0, hB.2.1, map_zero _⟩
    have five : (5 : ZMod 110) ∈ B.image axisProj := Finset.mem_image.mpr ⟨5, h5, by
      apply ZMod.val_injective 110
      exact (axisProj_val 5).trans (by decide)⟩
    have size : (B.image axisProj).card = 9 := by
      rw [Finset.card_image_of_injOn]
      · exact hB.1
      · intro x hx y hy eq
        apply grid_same_mod110_eq hB hx hy
        simpa only [axisProj_val] using congrArg ZMod.val eq
    obtain ⟨a, ha, r, overfull⟩ := axis_profiles_over support zero five size
    exact (not_lt_of_ge (axis_fiber_le_three hB ha r)) overfull

  intro A hsize hz hgen hnon
  by_contra hv
  have hbad : Bad A := ⟨hsize, hz, hgen, hnon, fun hc => hv (collision_violation hc)⟩
  obtain ⟨B, hB, heven, g, hg, hgB, hcross⟩ := exists_normalized_bad_global_min hbad
  have smaller : g < 11 := by
    by_contra! hlarge
    have eight := cross_grid_eight_odds hB heven hcross (by omega)
    have hsub : (B.filter fun x => x.val % 2 = 1) ⊆
        (B.filter fun x => x.val % 11 = 0) ∪ (B.filter fun x => x.val % 15 = 0) := by
      intro x hx
      obtain ⟨hxB, ho⟩ := Finset.mem_filter.mp hx
      have bound : g ≤ x.val.gcd 330 := by
        simpa using hcross 0 hB.2.1 (by decide) x hxB ho
      rcases odd_mid_val_classes ho (hlarge.trans bound) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB,h⟩)
    have total := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have c11 := class_bound hB 11 0 4 (by decide) (by decide) (by decide)
    have c15 := class_bound hB 15 0 3 (by decide) (by decide) (by decide)
    omega
  have cases' : g = 3 ∨ g = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    omega


  rcases cases' with rfl | rfl
  · obtain ⟨C, hC, heC, hc3, _, hfirst⟩ := affine_exchange_normalized_bad hB heven hgB hcross
    have cap : ∀ p ∈ ([(110,1), (30,2), (55,2), (15,3), (22,3), (11,4), (3,6)] : List (ℕ × ℕ)), ∀ r : ℕ,
        (C.filter fun x => x.val % p.1 = r).card ≤ p.2 := by
      intro p hp r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact class_bound hC _ r _ (by decide) (by decide) (by decide)
    have six := cap (3,6) (by decide) 0
    change (C.filter fun x => x.val % 3 = 0).card ≤ 6 at six
    have hsum := C.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
    have complement : (C.filter fun x => ¬ x.val % 3 = 0) =
        C.filter fun x => x.val % 3 ≠ 0 := by ext; simp
    rw [complement] at hsum
    have size := hC.1
    have lower : 3 ≤ (C.filter fun x => x.val % 3 ≠ 0).card := by omega
    apply hC.2.2.2.2
    by_cases hthree : (C.filter fun x => x.val % 3 ≠ 0).card = 3
    · exact three C hC.1 hC.2.1 hc3 hC.2.2.1 hC.2.2.2.1 heC hfirst cap hthree
    · exact many C hC.1 hC.2.1 hc3 hC.2.2.1 hC.2.2.2.1 heC hfirst cap (by omega)
  · exact exclude_five hB heven hgB hcross

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1

namespace Mod330.UpstreamClosure

theorem three : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro A hc h0 h3 hg hu _ _ _ hn
  change Mod330.Collision A
  by_contra hfree
  have bad : Mod330.Bad A := ⟨hc,h0,hg,hu,hfree⟩
  obtain ⟨B,hB,hz,ho,unique,d,_,missing⟩ := Mod330.six_multiple_lift bad h3 hn
  exact Mod110.Check.verify_sound Mod110.Check.SixClosed.closed hB hz ho unique missing

theorem many : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro A hc h0 h3 hg hu he _ _ hn
  exact Mod330.many_outsider_collision Mod330.CompactNumericFourthFirst.complete hc h0 h3 hg hu he hn

theorem original : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H1 := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.main three many

#print axioms three
#print axioms many
#print axioms original
end Mod330.UpstreamClosure
