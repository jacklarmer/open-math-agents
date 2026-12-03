import CliqueSoundRows

namespace Mod330.CliqueSound
open Finset Bits Differences CliqueGraph
set_option exponentiation.threshold 512

structure CoreOK (A X : Finset V) (m : Masks) : Prop where
  difference_lt : m.difference < 2^330
  pairSum_lt : m.pairSum < 2^330
  coordinate_clear : ∀ b ∈ A, b ∉ X → m.coordinate.testBit b.val = false
  difference_clear : ∀ b ∈ A, b ∉ X → ∀ c ∈ A, c ∉ X → c ≠ b →
    m.difference.testBit (c-b).val = false
  pairSum_clear : ∀ b ∈ A, b ∉ X → ∀ c ∈ A, c ∉ X → c ≠ b →
    m.pairSum.testBit (c+b).val = false

private theorem coreOK_zero (A X : Finset V) : CoreOK A X ⟨0,0,0⟩ := by
  constructor <;> simp

private theorem coreOK_add {A X : Finset V} (hA : Bad A) (hX : X ⊆ A)
    {a : V} (ha : a ∈ X) {m : Masks} (hm : CoreOK A X m)
    {row : ℕ} (hr : TracksD row a (X.erase a)) : CoreOK A X (addBounds m a.val row) := by
  refine ⟨Nat.or_lt_two_pow hm.difference_lt hr.1, ?_, ?_, ?_, ?_⟩
  · change (m.pairSum ||| Bits.rot row ((2*a.val)%330)) < 2^330
    rw [raw_twice]
    exact Nat.or_lt_two_pow hm.pairSum_lt (rot_lt row hr.1 _)
  · intro b hb hbX
    have hba : b ≠ a := fun e => hbX (e ▸ ha)
    have h0 := candidateBit_false hA.2.2.2.2 (hX ha)
      (insert_subset (mem_erase.mpr ⟨hba,hb⟩) (erase_subset_erase _ hX)) hr
      (fun h => hbX (mem_erase.mp h).2)
    change (m.coordinate ||| Bits.rot row a.val).testBit b.val = false
    simp [Nat.testBit_or,hm.coordinate_clear b hb hbX,h0]
  · intro b hb hbX c hc hcX hcb
    have h0 := old_constraint hA.2.2.2.2 hX ha hb hbX hc hcX hcb hr
    change (m.difference ||| row).testBit (c-b).val = false
    simp [Nat.testBit_or,hm.difference_clear b hb hbX c hc hcX hcb,h0.2.1]
  · intro b hb hbX c hc hcX hcb
    have h0 := old_constraint hA.2.2.2.2 hX ha hb hbX hc hcX hcb hr
    change (m.pairSum ||| Bits.rot row ((2*a.val)%330)).testBit (c+b).val = false
    simp only [raw_twice, Nat.testBit_or, hm.pairSum_clear b hb hbX c hc hcX hcb,
      h0.2.2, Bool.false_or]

private theorem boundsAux_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A)
    (ys : List ℕ) (hys : ∀ y ∈ ys, y ∈ xs) (m : Masks) (hm : CoreOK A (points xs) m) :
    ∃ z, boundsAux xs m ys = some z ∧ CoreOK A (points xs) z := by
  induction ys generalizing m with
  | nil => exact ⟨m,rfl,hm⟩
  | cons y ys ih =>
    have hy := hys y (by simp)
    obtain ⟨r,hr,htr⟩ := signedRow_ok hA (hmem y hy) hnd hbs hmem
    have hyval := ZMod.val_natCast_of_lt (n := 330) (hbs y hy)
    have hyX : (y : V) ∈ points xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)
    have had := coreOK_add hA (points_sub hmem) hyX hm htr
    rw [hyval] at hr had
    obtain ⟨z,hz,hzc⟩ := ih (fun t ht => hys t (List.mem_cons_of_mem _ ht)) _ had
    exact ⟨z, by simpa [boundsAux,hr] using hz,hzc⟩

theorem coreBounds_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) :
    ∃ m, coreBounds xs = some m ∧ CoreOK A (points xs) m :=
  boundsAux_ok hA hnd hbs hmem xs (fun _ h => h) _ (coreOK_zero _ _)

private theorem full_test (x : V) : CliqueGraph.full.testBit x.val = true := by
  exact (Nat.testBit_two_pow_sub_one 330 x.val).trans (decide_eq_true x.val_lt)

private theorem nonunit_mask_lt : nonunitMask < 2^330 := by decide

set_option maxRecDepth 10000 in
private theorem nonunit_mask_bits :
    ∀ z : Fin 330, z.val ≠ 0 → z.val.gcd 330 ≠ 1 → nonunitMask.testBit z.val = true := by decide

theorem pool_bit_of_ok {A X : Finset V} {m : Masks} (hm : CoreOK A X m) {b : V}
    (hb : b ∈ A) (hbX : b ∉ X) {pool : ℕ} (hp : pool.testBit b.val = true) :
    (allowedPool m pool).testBit b.val = true := by
  simp [allowedPool,Nat.testBit_and,Nat.testBit_xor,hp,full_test,hm.coordinate_clear b hb hbX]

theorem outgoing_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) {m : Masks} (hm : CoreOK A (points xs) m)
    {b : V} (hb : b ∈ A) (hbX : b ∉ points xs) :
    ∃ row, outgoing m xs b.val = some row ∧ ∀ c ∈ A, c ∉ points xs → c ≠ b →
      row.testBit c.val = true := by
  obtain ⟨r,hr,htr⟩ := signedRow_ok hA hb hnd hbs hmem
  rw [Finset.erase_eq_of_notMem hbX] at htr
  refine ⟨oldAdj m b.val &&& (CliqueGraph.full ^^^ CliqueGraph.rot r b.val),
    by simp [outgoing,hr],?_⟩
  intro c hc hcX hcb
  have hnew := fresh_constraint hA.2.2.2.2 (points_sub hmem) hb hbX hc hcX hcb htr
  have hg := raw_gcd_ne_one (hA.2.2.2.1 b hb c hc)
  rw [raw_sub_val] at hg
  have hnz : (c-b).val ≠ 0 := by simpa only [ne_eq, ZMod.val_eq_zero, sub_eq_zero] using hcb
  have hnon := nonunit_mask_bits ⟨(c-b).val,(c-b).val_lt⟩ hnz hg
  have hneg : step 0 b.val = (-b).val := by simpa only [step,Nat.zero_add] using raw_neg b
  change ((Bits.rot nonunitMask b.val &&& (CliqueGraph.full ^^^
    (Bits.rot m.difference b.val ||| Bits.rot m.pairSum (step 0 b.val)))) &&&
    (CliqueGraph.full ^^^ Bits.rot r b.val)).testBit c.val = true
  rw [hneg]
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,testBit_rot _ nonunit_mask_lt,
    testBit_rot _ hm.difference_lt,testBit_rot _ hm.pairSum_lt,sub_neg_eq_add,hnon,
    hm.difference_clear b hb hbX c hc hcX hcb,hm.pairSum_clear b hb hbX c hc hcX hcb,
    full_test,hnew]
  rfl

#print axioms coreBounds_ok
#print axioms pool_bit_of_ok
#print axioms outgoing_ok
end Mod330.CliqueSound
