import FastClass
import CliqueForward
import CliqueBad

namespace Mod330.AtLeastFourTail

open Finset CliqueSound
set_option exponentiation.threshold 512

def outsiderCount (A : Finset V) : ℕ := (A.filter fun x => x.val % 3 ≠ 0).card

/-- Any five-point core containing the two designated multiples of three
already meets the bound on the number of outsiders. -/
theorem pivot_core_bound {W : Finset V} (hw : W.card = 5) (h0 : 0 ∈ W) (h3 : 3 ∈ W) :
    outsiderCount W ≤ 3 := by
  have sub : ({0,3} : Finset V) ⊆ W.filter (fun x => x.val % 3 = 0) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨h0,by decide⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact mem_filter.mpr ⟨h3,by decide⟩
  have hc := card_le_card sub
  have htwo : ({0,3} : Finset V).card = 2 := by decide
  rw [htwo] at hc
  have hsum := W.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
  have he : W.filter (fun x => ¬ x.val % 3 = 0) = W.filter (fun x => x.val % 3 ≠ 0) := by
    ext x
    simp
  rw [he,hw] at hsum
  unfold outsiderCount
  omega

theorem tail_count {A W : Finset V} (hs : W ⊆ A) :
    outsiderCount (A \ W) = outsiderCount A - outsiderCount W := by
  have he : (A \ W).filter (fun x => x.val % 3 ≠ 0) =
      (A.filter (fun x => x.val % 3 ≠ 0)) \ (W.filter (fun x => x.val % 3 ≠ 0)) := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  unfold outsiderCount
  rw [he,card_sdiff_of_subset (filter_subset_filter _ hs)]

theorem tail_outsider {A W : Finset V} (hs : W ⊆ A)
    (ha : 4 ≤ outsiderCount A) (hw : outsiderCount W ≤ 3) :
    ∃ x ∈ A \ W, x.val % 3 ≠ 0 := by
  have hn := tail_count hs
  have hpos : 0 < outsiderCount (A \ W) := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

def hasTailOutsider (a b c d : ℕ) := [a,b,c,d].any (fun n => n % 3 != 0)

/-- Exact sorted representatives of the four missing members, one of which
lies outside the zero class modulo three. -/
theorem sorted_tail {A W : Finset V} (hA : Bad A) (hs : W ⊆ A)
    (hw : W.card = 5) (houts : 4 ≤ outsiderCount A) (hcore : outsiderCount W ≤ 3) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ [a,b,c,d].Nodup ∧
      (∀ n, n ∈ [a,b,c,d] ↔ n ∈ (A \ W).image ZMod.val) ∧
      hasTailOutsider a b c d = true := by
  let N := (A \ W).image ZMod.val
  have hcard : N.card = 4 := by
    rw [show N.card = (A \ W).card from card_image_of_injective _ (ZMod.val_injective 330),
      card_sdiff_of_subset hs,hA.1,hw]
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp ((N.length_sort (· ≤ ·)).trans hcard)
  have hsort := N.sortedLT_sort
  simp [he,List.sortedLT_iff_pairwise] at hsort
  have hmem (n : ℕ) : n ∈ [a,b,c,d] ↔ n ∈ N := by
    rw [← he]
    exact N.mem_sort (· ≤ ·)
  obtain ⟨z,hz,hz3⟩ := tail_outsider hs houts hcore
  refine ⟨a,b,c,d,by omega,by omega,by omega,he ▸ N.sort_nodup (· ≤ ·),hmem,?_⟩
  exact List.any_eq_true.mpr ⟨z.val,(hmem z.val).mpr (mem_image.mpr ⟨z,hz,rfl⟩),
    by simpa only [bne_iff_ne] using hz3⟩

def outsiderMask : ℕ := CliqueGraph.full ^^^ Fast.classMask 3 0
def room (pool : ℕ) : Bool := pool &&& outsiderMask != 0

private theorem fullBit (x : V) : CliqueGraph.full.testBit x.val = true :=
  (Nat.testBit_two_pow_sub_one 330 x.val).trans (decide_eq_true x.val_lt)

theorem room_of_bit {pool : ℕ} {x : V} (hx : x.val % 3 ≠ 0)
    (hp : pool.testBit x.val = true) : room pool = true := by
  have ch := Fast.classMask_testBit (d := 3) (r := 0) (by decide) (by decide) (by decide) x.val_lt
  have hb : (pool &&& outsiderMask).testBit x.val = true := by
    simp only [Nat.testBit_and,outsiderMask,Nat.testBit_xor,hp,fullBit,ch,decide_eq_false hx]
    rfl
  apply bne_iff_ne.mpr
  intro e
  simp [e] at hb

theorem room_of_cover {A W : Finset V} (hs : W ⊆ A) (ha : 4 ≤ outsiderCount A)
    (hw : outsiderCount W ≤ 3) {pool : ℕ} (cover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    room pool = true := by
  obtain ⟨x,hx,hx3⟩ := tail_outsider hs ha hw
  exact room_of_bit hx3 (cover x hx)

/-- Refine the existing forward old-center graph with one test before any row
construction, one after filtering, and a short-circuit test at its leaves. -/
def forward (xs : List ℕ) (pool : ℕ) : Bool := Id.run do
  if !room pool then return false
  let some m := CliqueGraph.coreBounds xs | return false
  let p := CliqueGraph.allowedPool m pool
  if !room p then return false
  return Clique.four p (CliqueGraph.oldAdj m) fun a b c d =>
    hasTailOutsider a b c d && CliqueGraph.legalNine (xs ++ [a,b,c,d])

theorem forward_of_bad {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true)
    (houts : 4 ≤ outsiderCount A) (hcore : outsiderCount (points xs) ≤ 3) :
    forward xs pool = true := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,distinct,extra,hguard⟩ := sorted_tail ha hsub hw houts hcore
  have coreMem {x : ℕ} (hx : x ∈ xs) : (x:V) ∈ points xs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have info (x : ℕ) (hx : x ∈ [a,b,c,d]) : x < 330 ∧ (x : V) ∈ A \ points xs := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ((extra x).mp hx)
    exact ⟨y.val_lt,by simpa only [ZMod.natCast_zmod_val] using hy⟩
  have hcoreMem (x : ℕ) (hx : x ∈ xs) := hsub (coreMem hx)
  have hn' := List.Nodup.of_map _ hn
  have both : (xs++[a,b,c,d]).Nodup := by
    refine List.nodup_append'.mpr ⟨hn',distinct,?_⟩
    intro x hx hy
    exact (mem_sdiff.mp (info x hy).2).2 (coreMem hx)
  obtain ⟨m,hstat,hok⟩ := coreBounds_ok ha hn' hxs hcoreMem
  have cover (y : V) (hy : y ∈ A \ points xs) : (CliqueGraph.allowedPool m pool).testBit y.val = true :=
    pool_bit_of_ok hok (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 (hm y hy)
  have hinit := room_of_cover hsub houts hcore hm
  have hready := room_of_cover hsub houts hcore cover
  have members (x : ℕ) (hx : x ∈ [a,b,c,d]) : (CliqueGraph.allowedPool m pool).testBit x = true :=
    by simpa only [ZMod.val_natCast_of_lt (info x hx).1] using cover _ (info x hx).2
  have edges (x y : ℕ) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) (hxy : x < y) :
      (CliqueGraph.oldAdj m x).testBit y = true := by
    obtain ⟨xt,hxout⟩ := info x hx
    obtain ⟨yt,hyout⟩ := info y hy
    obtain ⟨r,ho,he⟩ := outgoing_ok ha hn' hxs hcoreMem hok (mem_sdiff.mp hxout).1 (mem_sdiff.mp hxout).2
    have high := he (y : V) (mem_sdiff.mp hyout).1 (mem_sdiff.mp hyout).2
      (fun h => hxy.ne' (cast_inj_in_range yt xt h))
    rw [ZMod.val_natCast_of_lt xt] at ho
    rw [ZMod.val_natCast_of_lt yt] at high
    cases hrow : CliqueGraph.signedRow x xs with
    | none => simp [CliqueGraph.outgoing,hrow] at ho
    | some s =>
      simp [CliqueGraph.outgoing,hrow] at ho
      rw [← ho,Nat.testBit_and,Bool.and_eq_true] at high
      exact high.1
  have hlegal := legalNine_ok ha both
    (fun n hn => (List.mem_append.mp hn).elim (hxs n) (fun h => (info n h).1))
    (fun n hn => (List.mem_append.mp hn).elim (hcoreMem n) (fun h => (mem_sdiff.mp (info n h).2).1))
  have ia : a ∈ [a,b,c,d] := by simp
  have ib : b ∈ [a,b,c,d] := by simp
  have ic : c ∈ [a,b,c,d] := by simp
  have id' : d ∈ [a,b,c,d] := by simp
  simp only [forward,hinit,hstat,hready,Bool.not_true, Bool.false_eq_true,↓reduceIte]
  exact Clique.four_of_witness (Nat.lt_of_le_of_lt Nat.and_le_left hbound) hab hbc hcd
    (members _ ia) (members _ ib) (members _ ic) (members _ id') (edges _ _ ia ib hab)
    (edges _ _ ia ic (hab.trans hbc)) (edges _ _ ia id' (hab.trans (hbc.trans hcd)))
    (edges _ _ ib ic hbc) (edges _ _ ib id' (hbc.trans hcd)) (edges _ _ ic id' hcd)
    (by simp [hguard,hlegal])

#print axioms sorted_tail
#print axioms room_of_cover
#print axioms forward_of_bad
end Mod330.AtLeastFourTail
