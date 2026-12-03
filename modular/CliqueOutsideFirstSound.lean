import CliqueOutsideFirst
import CliqueSoundMasks
import CliqueSound

namespace Mod330.CliqueGraph
open Finset CliqueSound

/-- Extract the core-center edge certified by any successful outgoing row. -/
theorem oldAdj_bit_of_outgoing {xs : List ℕ} {m : Masks} {x y r : ℕ}
    (hout : outgoing m xs x = some r) (hbit : r.testBit y = true) :
    (oldAdj m x).testBit y = true := by
  cases hs : signedRow x xs with
  | none => simp [outgoing,hs] at hout
  | some s =>
    have he : oldAdj m x &&& (full ^^^ rot s x) = r := by simpa [outgoing,hs] using hout
    rw [← he,Nat.testBit_and,Bool.and_eq_true] at hbit
    exact hbit.1

/-- The first vertex can occur anywhere in the numerical order. The remaining
three follow the two strict suffix cuts in the executable. -/
theorem firstMarked_of_witness {xs : List ℕ} {m : Masks} {marked pool a b c d : ℕ}
    (hcore : coreBounds xs = some m) (hbound : pool < 2^330)
    (hcoords : ∀ x ∈ [a,b,c,d], (allowedPool m pool).testBit x = true)
    (hmark : marked.testBit a = true) (hbc : b < c) (hcd : c < d)
    (habEdge : (oldAdj m a).testBit b = true) (hacEdge : (oldAdj m a).testBit c = true)
    (hadEdge : (oldAdj m a).testBit d = true) (hbcEdge : (oldAdj m b).testBit c = true)
    (hbdEdge : (oldAdj m b).testBit d = true) (hcdEdge : (oldAdj m c).testBit d = true)
    (hlegal : legalNine (xs++[a,b,c,d]) = true) : firstMarked marked xs pool = true := by
  let p := allowedPool m pool
  let pa := p &&& oldAdj m a
  let pab := Clique.neighborsAfter pa (oldAdj m b) b
  let pabc := Clique.neighborsAfter pab (oldAdj m c) c
  have hp : p < 2^330 := Nat.lt_of_le_of_lt Nat.and_le_left hbound
  have hA : pa < 2^330 := Nat.lt_of_le_of_lt Nat.and_le_left hp
  have hAB : pab < 2^330 := (Clique.neighborsAfter_le ..).trans_lt hA
  have hABC : pabc < 2^330 := (Clique.neighborsAfter_le ..).trans_lt hAB
  have ha := hcoords a (by simp)
  have haraw : pool.testBit a = true := by
    rw [allowedPool,Nat.testBit_and,Bool.and_eq_true] at ha
    exact ha.1
  have hz : pool &&& marked ≠ 0 := by
    have he : (pool &&& marked).testBit a = true := by simp [Nat.testBit_and,haraw,hmark]
    intro h
    simp [h] at he
  have hab : pa.testBit b = true := by simp [pa,p,Nat.testBit_and,habEdge,hcoords b (by simp)]
  have hac : pa.testBit c = true := by simp [pa,p,Nat.testBit_and,hacEdge,hcoords c (by simp)]
  have had : pa.testBit d = true := by simp [pa,p,Nat.testBit_and,hadEdge,hcoords d (by simp)]
  have hbc' : pab.testBit c = true := Clique.bit_neighborsAfter hbc hac hbcEdge
  have hbd' : pab.testBit d = true := Clique.bit_neighborsAfter (hbc.trans hcd) had hbdEdge
  have hcd' : pabc.testBit d = true := Clique.bit_neighborsAfter hcd hbd' hcdEdge
  have hfirst : (p &&& marked).testBit a = true := by simp [p,Nat.testBit_and,ha,hmark]
  simp only [firstMarked,beq_iff_eq,if_neg hz,hcore]
  exact List.any_eq_true.mpr
    ⟨a,Clique.mem_members (Nat.lt_of_le_of_lt Nat.and_le_left hp) hfirst,List.any_eq_true.mpr
      ⟨b,Clique.mem_members hA hab,List.any_eq_true.mpr
        ⟨c,Clique.mem_members hAB hbc',List.any_eq_true.mpr ⟨d,Clique.mem_members hABC hcd',hlegal⟩⟩⟩⟩

private theorem three_after_marked {xs : List ℕ} {A : Finset V} {a : V} (hA : Bad A)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (ha : a ∈ A \ points xs) :
    ∃ b c d : ℕ, b<c ∧ c<d ∧ [a.val,b,c,d].Nodup ∧
      ∀ x ∈ [a.val,b,c,d], x < 330 ∧ (x:V) ∈ A \ points xs := by
  let T := (A \ points xs).erase a
  let N := T.image ZMod.val
  have hcard : N.card = 3 := by
    rw [show N.card = T.card from card_image_of_injective _ (ZMod.val_injective 330),
      show T.card = (A \ points xs).card - 1 from card_erase_of_mem ha,
      card_sdiff_of_subset hsub,hA.1,hw]
  obtain ⟨b,c,d,he⟩ := List.length_eq_three.mp (N.length_sort (· ≤ ·) |>.trans hcard)
  have hs := N.sortedLT_sort
  simp [he,List.sortedLT_iff_pairwise] at hs
  have hmore (x : ℕ) (hx : x ∈ [b,c,d]) : x < 330 ∧ (x:V) ∈ A \ points xs ∧ (x:V) ≠ a := by
    have hsort : x ∈ N.sort := he ▸ hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((N.mem_sort (· ≤ ·)).mp hsort)
    obtain ⟨hne,hin⟩ := mem_erase.mp hv
    simpa only [ZMod.natCast_zmod_val] using And.intro v.val_lt (And.intro hin hne)
  have fresh : a.val ∉ [b,c,d] := fun h => (hmore _ h).2.2 (ZMod.natCast_zmod_val a)
  refine ⟨b,c,d,by omega,by omega,List.nodup_cons.mpr ⟨fresh,he ▸ N.sort_nodup (· ≤ ·)⟩,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨a.val_lt,by simpa only [ZMod.natCast_zmod_val] using ha⟩
  · exact ⟨(hmore x hx).1,(hmore x hx).2.1⟩

/-- A marked outsider in a covered bad nine-set forces the marked-first
checker to accept, independently of the marked outsider's rank. -/
theorem firstMarked_of_bad_of_four {xs : List ℕ} {pool marked : ℕ} {A : Finset V} {a : V}
    (ha : Bad A) (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) (haOut : a ∈ A \ points xs)
    (hmark : marked.testBit a.val = true) : firstMarked marked xs pool = true := by
  obtain ⟨b,c,d,hbc,hcd,hnd,extra⟩ := three_after_marked ha hsub hw haOut
  have coreMem (x : ℕ) (hx : x ∈ xs) : (x:V) ∈ points xs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hnatural := List.Nodup.of_map _ hn
  have both : (xs++[a.val,b,c,d]).Nodup := by
    refine List.nodup_append'.mpr ⟨hnatural,hnd,?_⟩
    intro x hx hy
    exact (mem_sdiff.mp (extra x hy).2).2 (coreMem x hx)
  have hcoreMem (x : ℕ) (hx : x ∈ xs) : (x:V) ∈ A := hsub (coreMem x hx)
  obtain ⟨m,hcore,hok⟩ := coreBounds_ok ha hnatural hxs hcoreMem
  have present (x : ℕ) (hx : x ∈ [a.val,b,c,d]) := (mem_sdiff.mp (extra x hx).2).1
  have fresh (x : ℕ) (hx : x ∈ [a.val,b,c,d]) := (mem_sdiff.mp (extra x hx).2).2
  have coords (x : ℕ) (hx : x ∈ [a.val,b,c,d]) : (allowedPool m pool).testBit x = true := by
    have hh := pool_bit_of_ok hok (present x hx) (fresh x hx) (hm _ (extra x hx).2)
    simpa only [ZMod.val_natCast_of_lt (extra x hx).1] using hh
  have edge (x y : ℕ) (hx : x ∈ [a.val,b,c,d]) (hy : y ∈ [a.val,b,c,d]) (hne : y ≠ x) :
      (oldAdj m x).testBit y = true := by
    obtain ⟨r,ho,gr⟩ := outgoing_ok ha hnatural hxs hcoreMem hok (present x hx) (fresh x hx)
    have hne' : (y:V) ≠ (x:V) := fun he => hne (cast_inj_in_range (extra y hy).1 (extra x hx).1 he)
    have h := oldAdj_bit_of_outgoing ho (gr _ (present y hy) (fresh y hy) hne')
    simpa only [ZMod.val_natCast_of_lt (extra x hx).1,ZMod.val_natCast_of_lt (extra y hy).1] using h
  have hal : a.val ∉ [b,c,d] := (List.nodup_cons.mp hnd).1
  have hba : b ≠ a.val := fun he => hal (by simp [← he])
  have hca : c ≠ a.val := fun he => hal (by simp [← he])
  have hda : d ≠ a.val := fun he => hal (by simp [← he])
  apply firstMarked_of_witness hcore hbound coords hmark hbc hcd
    (edge _ _ (by simp) (by simp) hba) (edge _ _ (by simp) (by simp) hca)
    (edge _ _ (by simp) (by simp) hda) (edge _ _ (by simp) (by simp) hbc.ne')
    (edge _ _ (by simp) (by simp) (hbc.trans hcd).ne') (edge _ _ (by simp) (by simp) hcd.ne')
  apply legalNine_ok ha both
  · intro x hx
    exact (List.mem_append.mp hx).elim (hxs x) (fun h => (extra x h).1)
  · intro x hx
    exact (List.mem_append.mp hx).elim (hcoreMem x) (present x)

#print axioms firstMarked_of_witness
#print axioms firstMarked_of_bad_of_four
end Mod330.CliqueGraph
