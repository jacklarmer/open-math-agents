import OutsideScan
import OutsiderCapacity

namespace Mod330.Outside
open Finset

def missing (A W : Finset V) : Finset V := (A \ W).filter (fun x => x.val % 3 ≠ 0)

private theorem missing_insert (A W : Finset V) (b : V) :
    missing A (insert b W) = (missing A W).erase b := by
  ext x
  simp only [missing,mem_filter,mem_sdiff,mem_insert,mem_erase,not_or]
  tauto

private theorem first_hit {T : Finset V} (xs : List ℕ) (hn : T.Nonempty)
    (h : ∀ y ∈ T, y.val ∈ xs) :
    ∃ b ∈ T, ∃ pre post : List ℕ, xs = pre ++ b.val :: post ∧
      ∀ y ∈ T.erase b, y.val ∈ post := by
  induction xs with
  | nil =>
    obtain ⟨b,hb⟩ := hn
    exact False.elim (List.not_mem_nil (h b hb))
  | cons j js ih =>
    by_cases hj : ∃ b ∈ T, b.val = j
    · obtain ⟨b,hb,rfl⟩ := hj
      refine ⟨b,hb,[],js,rfl,?_⟩
      intro y hy
      obtain ⟨hne,hmem⟩ := mem_erase.mp hy
      exact (List.mem_cons.mp (h y hmem)).resolve_left (fun e => hne (ZMod.val_injective 330 e))
    · obtain ⟨b,hb,pre,post,he,rest⟩ := ih (fun y hy =>
        (List.mem_cons.mp (h y hy)).resolve_left (fun e => hj ⟨y,hy,e⟩))
      exact ⟨b,hb,j::pre,post,congrArg (j :: ·) he,rest⟩

private theorem length_of_cover {T : Finset V} {xs : List ℕ} (h : ∀ x ∈ T, x.val ∈ xs) :
    T.card ≤ xs.length := by
  calc
    T.card = (T.image ZMod.val).card := (card_image_of_injective T (ZMod.val_injective 330)).symm
    _ ≤ xs.toFinset.card := card_le_card (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact List.mem_toFinset.mpr (h b hb))
    _ ≤ xs.length := List.toFinset_card_le _

/-- The state invariant relates a genuine partial set to its computational
state. The final four-point checker receives the complete unchosen suffix. -/
theorem witness_of_bad {σ : Type} {A : Finset V} {advance : σ → ℕ → σ}
    {trim : σ → ℕ → List ℕ → List ℕ} {finish : σ → List ℕ → ℕ}
    (Live : σ → Finset V → Prop)
    (update : ∀ {s W} (b : V), Live s W → b ∈ A → b ∉ W →
      Live (advance s b.val) (insert b W))
    (safe : ∀ {s W} (b y : V) (tail : List ℕ), Live s W → b ∈ A → b ∉ W →
      y ∈ A → y ∉ insert b W → y.val ∈ tail → y.val ∈ trim (advance s b.val) b.val tail)
    (bounded : ∀ s b (tail : List ℕ), (∀ n ∈ tail, n < 330) →
      ∀ n ∈ trim s b tail, n < 330)
    (terminal : ∀ {s W} (pool : List ℕ), Live s W → W.card = 5 →
      (∀ n ∈ pool, n < 330) → (∀ y ∈ A \ W, y.val ∈ pool) → 0 < finish s pool)
    (k : ℕ) {s : σ} {W : Finset V} {outs ins : List ℕ} (live : Live s W)
    (size : k + W.card = 5) (need : k ≤ (missing A W).card)
    (ob : ∀ n ∈ outs, n < 330) (ib : ∀ n ∈ ins, n < 330)
    (outCover : ∀ y ∈ missing A W, y.val ∈ outs)
    (inCover : ∀ y ∈ A \ W, y.val % 3 = 0 → y.val ∈ ins) :
    OutsideScan.Witness advance trim finish k s outs ins := by
  induction k generalizing s W outs ins with
  | zero =>
    apply OutsideScan.Witness.endPhase
    apply terminal _ live (by omega) (fun n hn => (List.mem_append.mp hn).elim (ob n) (ib n))
    intro y hy
    by_cases h : y.val % 3 = 0
    · exact List.mem_append_right _ (inCover y hy h)
    · exact List.mem_append_left _ (outCover y (mem_filter.mpr ⟨hy,h⟩))
  | succ k ih =>
    obtain ⟨b,hb,pre,tail,rfl,htail⟩ := first_hit outs (card_pos.mp (by omega)) outCover
    obtain ⟨hbAW,_⟩ := mem_filter.mp hb
    obtain ⟨hbA,hbW⟩ := mem_sdiff.mp hbAW
    have live' := update b live hbA hbW
    have hsize : k + (insert b W).card = 5 := by rw [card_insert_of_notMem hbW]; omega
    have hneed : k ≤ (missing A (insert b W)).card := by
      rw [missing_insert,card_erase_of_mem hb]
      omega
    have houts (y : V) (hy : y ∈ missing A (insert b W)) :
        y.val ∈ trim (advance s b.val) b.val tail := by
      obtain ⟨hyA,hyW⟩ := mem_sdiff.mp (mem_filter.mp hy).1
      apply safe b y tail live hbA hbW hyA hyW
      exact htail y ((missing_insert A W b) ▸ hy)
    have hins (y : V) (hy : y ∈ A \ insert b W) (hp : y.val % 3 = 0) :
        y.val ∈ trim (advance s b.val) b.val ins := by
      obtain ⟨hyA,hyW⟩ := mem_sdiff.mp hy
      exact safe b y ins live hbA hbW hyA hyW (inCover y
        (mem_sdiff.mpr ⟨hyA,fun h => hyW (mem_insert_of_mem h)⟩) hp)
    have tb (n : ℕ) (hn : n ∈ tail) : n < 330 :=
      ob n (List.mem_append_right _ (List.mem_cons_of_mem _ hn))
    exact OutsideScan.Witness.choose (hneed.trans (length_of_cover houts))
      (ih live' hsize hneed (bounded _ _ _ tb) (bounded _ _ _ ib) houts hins)

/-- At the initial pair 0,3, the mod-three cardinality bound supplies the
three forced outsiders required by the outer search. -/
theorem three_at_seed {A : Finset V} (hA : Bad A) :
    3 ≤ (missing A {0,3}).card := by
  have eqf : missing A {0,3} = A.filter (fun x => x.val % 3 ≠ 0) := by
    ext x
    simp only [missing,mem_filter,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨⟨h,_⟩,hp⟩ => ⟨h,hp⟩
    · rintro ⟨h,hp⟩
      refine ⟨⟨h,?_⟩,hp⟩
      rintro (rfl | rfl) <;> exact hp (by decide)
  rw [eqf]
  exact bad_three_outsiders hA

/-- A sound three-outsider prefix and four-point leaf checker must count every
bad normalized nine-set containing three. -/
theorem positive_at_seed {σ : Type} {A : Finset V} (hA : Bad A)
    {advance : σ → ℕ → σ} {trim : σ → ℕ → List ℕ → List ℕ}
    {finish : σ → List ℕ → ℕ} (Live : σ → Finset V → Prop)
    (update : ∀ {s W} (b : V), Live s W → b ∈ A → b ∉ W →
      Live (advance s b.val) (insert b W))
    (safe : ∀ {s W} (b y : V) (tail : List ℕ), Live s W → b ∈ A → b ∉ W →
      y ∈ A → y ∉ insert b W → y.val ∈ tail → y.val ∈ trim (advance s b.val) b.val tail)
    (bounded : ∀ s b (tail : List ℕ), (∀ n ∈ tail, n < 330) →
      ∀ n ∈ trim s b tail, n < 330)
    (terminal : ∀ {s W} (pool : List ℕ), Live s W → W.card = 5 →
      (∀ n ∈ pool, n < 330) → (∀ y ∈ A \ W, y.val ∈ pool) → 0 < finish s pool)
    {seed : σ} {pool : List ℕ} (live : Live seed {0,3})
    (pb : ∀ n ∈ pool, n < 330)
    (cover : ∀ y ∈ A \ {0,3}, y.val ∈ pool) :
    0 < OutsideScan.count advance trim finish 3 seed
        (pool.filter fun n => n % 3 != 0) (pool.filter fun n => n % 3 == 0) := by
  apply OutsideScan.positive_of_witness
  apply witness_of_bad Live update safe bounded terminal 3 live (by decide) (three_at_seed hA)
    (fun n hn => pb n (List.mem_filter.mp hn).1) (fun n hn => pb n (List.mem_filter.mp hn).1)
  · intro y hy
    obtain ⟨hm,hp⟩ := mem_filter.mp hy
    exact List.mem_filter.mpr ⟨cover y hm,by simpa using hp⟩
  · intro y hy hp
    exact List.mem_filter.mpr ⟨cover y hy,by simpa using hp⟩

#print axioms witness_of_bad
#print axioms three_at_seed
#print axioms positive_at_seed
end Mod330.Outside
