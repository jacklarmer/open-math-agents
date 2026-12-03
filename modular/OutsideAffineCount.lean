import OutsideAffineGuard
import OutsideAffineMin
import OutsideChildAffine
import OutsideEndpoint
import CliqueForwardSound

namespace Mod330.OutsideAffineModel
open Finset

private theorem lower_le {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) (hp : x%3 ≠ 0) :
    lower xs ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · simp [lower,hp]
    · simp only [lower]
      split
      · exact ih hm
      · exact (min_le_right _ _).trans (ih hm)

abbrev Canonical (A : Finset V) (b : V) (child : Bool) : Prop :=
  ∀ (t s y : V) (u : Vˣ), t∈A → t.val%2=0 → (child=true → t.val%3=0) →
    s∈A → (u:V)*(s-t)=3 → y∈A → ((u:V)*(y-t)).val%3≠0 →
    b.val ≤ ((u:V)*(y-t)).val

abbrev Accepts (A : Finset V) (board : List ℕ → ℕ → Bool) : Prop :=
  ∀ {xs : List ℕ} {pool : ℕ}, (∀ n∈xs, n<330) →
    (xs.map (fun n : ℕ => (n:V))).Nodup → CliqueSound.points xs ⊆ A →
    (CliqueSound.points xs).card = 5 → (0:V)∈CliqueSound.points xs →
    (3:V)∈CliqueSound.points xs → pool < 2^330 →
    (∀ y ∈ A \ CliqueSound.points xs, pool.testBit y.val = true) → board xs pool = true

theorem positive_of_canonical {A : Finset V} {b : V} {child : Bool}
    (hA : Bad A) (he : (A.filter fun x => x.val%2=0).card ≤ 4) (h3 : (3:V)∈A)
    (hb : b∈A) (ho : b.val%3≠0) (hc : Canonical A b child) {board : List ℕ→ℕ→Bool}
    (hboard : Accepts A board) : 0 < count child board := by
  let Inv (s : OutsideModel.Frame) (W : Finset V) : Prop :=
    OutsidePrefix.Live A s W ∧ (0:V)∈W ∧ (3:V)∈W
  apply Outside.positive_at_seed hA Inv
    (fun b h hb hf => ⟨OutsidePrefix.advance_live b h.1 hb hf,mem_insert_of_mem h.2.1,
      mem_insert_of_mem h.2.2⟩)
    (fun b y tail h => OutsidePrefix.trim_safe hA he b y tail h.1)
    OutsidePrefix.trim_bounded _ (show Inv _ _ from ⟨OutsidePrefix.seed_live hA h3,by simp,by simp⟩)
    OutsidePrefix.pool_bounded (OutsidePrefix.pool_covers hA he h3)
  intro s W pool hInv hcard hsmall cover
  obtain ⟨live,h0W,h3W⟩ := hInv
  have hs : CliqueSound.points s.points ⊆ A := live.points.symm ▸ live.sub
  have hmember (n : ℕ) (hn : n∈s.points) : (n:V)∈A :=
    hs (List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,hn,rfl⟩))
  have hk : min (lower s.points) (lower pool) ≤ b.val := by
    by_cases hw : b∈W
    · rw [←live.points] at hw
      obtain ⟨n,hn,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      have hv : n = b.val := by simpa [ZMod.val_natCast_of_lt (live.bounds n hn)] using congrArg ZMod.val heq
      exact (min_le_left _ _).trans (lower_le (hv ▸ hn) ho)
    · exact (min_le_right _ _).trans (lower_le (cover b (mem_sdiff.mpr ⟨hb,hw⟩)) ho)
  have hg := good_of_min b hk live.bounds hmember hc
  have hd := hboard live.bounds live.nodup hs (by rw [live.points,hcard])
    (live.points.symm ▸ h0W) (live.points.symm ▸ h3W)
    (OutsideModel.mask_lt hsmall) (fun y hy => OutsideModel.mask_bit (cover y
      (by simpa only [live.points] using hy)))
  simp [finish,hg,hd]

/-- A closed zero for the affine-pruned forward graph implies the original
registered gcd-330 leaf without any numerical assumption about its sectors. -/
theorem registered_of_count (hzero : count false CliqueGraph.forward = 0) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard h0 hgen hunit
  by_contra hn
  have hA : Bad A := ⟨hcard,h0,hgen,hunit,fun h => hn (collision_violation h)⟩
  obtain ⟨B,b,hB,he,h3,_,hb,ho,_,hmin⟩ := exists_affine_min_outsider hA
  have hcanon : Canonical B b false := fun t s y u ht ht2 _ hs eq hy hyo =>
    hmin t s y u ht ht2 hs eq hy hyo
  exact (Nat.ne_of_gt (positive_of_canonical hB he h3 hb ho hcanon
    (fun hs hd hsub hw _ _ => CliqueGraph.forward_of_bad_of_four hB hs hd hsub hw))) hzero

/-- The same concrete affine filter, restricted to origins divisible by three,
works inside each fixed outsider count and preserves that count exactly. -/
theorem child_positive {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val%2=0).card ≤ 4) (h3 : (3:V)∈A) (hm : CrossGcdMin A 3)
    {board : List ℕ→ℕ→Bool}
    (proof : ∀ B : Finset V, Bad B → outsideCount B = outsideCount A → Accepts B board) :
    0 < count true board := by
  obtain ⟨B,b,hB,heB,h3B,_,hn,hb,ho,_,hmin⟩ := exists_min_outsider_same_count hA he h3 hm
  have hcanon : Canonical B b true := by
    intro t s y u ht ht2 ht3 hs eq hy hyo
    apply hmin t s y u ht ht2 hs eq hy hyo
    rw [ht3 rfl]
    rfl
  exact positive_of_canonical hB heB h3B hb ho hcanon (proof B hB hn)

#print axioms positive_of_canonical
#print axioms registered_of_count
#print axioms child_positive
end Mod330.OutsideAffineModel
