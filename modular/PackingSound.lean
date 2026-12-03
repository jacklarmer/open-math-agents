import DifferenceSupport

namespace Mod330.Packing

open Finset Bits Differences

set_option exponentiation.threshold 512

/-- Difference support after choosing one more centered direction. -/
def enlarged (m : ℕ) (d : V) : ℕ :=
  m ||| rot m d.val ||| rot m (-d).val

def eligible (m : ℕ) (ds : List V) : List V :=
  ds.filter fun d => !m.testBit d.val

/-- Try the first available direction and then the suffix without it. Fuel
is initialized to the list length and bounds the number of suffix operations. -/
def packsAux : ℕ → ℕ → List V → ℕ → Bool
  | 0, _, _, n => decide (n = 0)
  | _+1, _, _, 0 => true
  | _+1, _, [], _+1 => false
  | fuel+1, m, d::ds, k+1 =>
    if k ≤ ds.length then
      ((!m.testBit d.val) && packsAux fuel (enlarged m d) (eligible (enlarged m d) ds) k)
        || packsAux fuel m ds (k+1)
    else false

/-- In increasing residue order, materialize the set bits of a candidate mask. -/
def maskSteps (pool : ℕ) : List V :=
  ((List.range 330).map fun i : ℕ => (i:V)).filter fun d => pool.testBit d.val

def packs (m pool need : ℕ) : Bool :=
  let ds := eligible m (maskSteps pool)
  packsAux ds.length m ds need

theorem mem_maskSteps {m : ℕ} {d : V} : d ∈ maskSteps m ↔ m.testBit d.val = true := by
  rw [maskSteps,List.mem_filter]
  constructor
  · exact And.right
  · exact fun h => ⟨List.mem_map.mpr
      ⟨d.val,List.mem_range.mpr d.val_lt,ZMod.natCast_zmod_val d⟩,h⟩

private theorem completion_card_le (T : Finset V) (a : V) (ds : List V)
    (h : ∀ x ∈ T, x-a ∈ ds) : T.card ≤ ds.length := by
  have hinj : Function.Injective (fun x : V => x-a) := fun _ _ he => sub_left_inj.mp he
  calc
    T.card = (T.image fun x => x-a).card := (card_image_of_injective T hinj).symm
    _ ≤ ds.toFinset.card := card_le_card (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact List.mem_toFinset.mpr (h x hx))
    _ ≤ ds.length := List.toFinset_card_le _

private theorem aux_of_completion (fuel : ℕ) {m n : ℕ} {ds : List V}
    {A X T : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) (hT : T ⊆ A.erase a)
    (hdis : ∀ x ∈ T, x ∉ X) (hm : TracksD m a X)
    (hcover : ∀ x ∈ T, x-a ∈ ds) (hsize : T.card = n) (hf : ds.length ≤ fuel) :
    packsAux fuel m ds n = true := by
  induction fuel generalizing m n ds X T with
  | zero =>
    have hlen : n ≤ ds.length := hsize ▸ completion_card_le T a ds hcover
    have : n = 0 := by omega
    simp [packsAux,this]
  | succ fuel ih =>
    have hlen : n ≤ ds.length := hsize ▸ completion_card_le T a ds hcover
    cases n with
    | zero => rfl
    | succ k =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
        have hk : k ≤ ds.length := by simpa using hlen
        have htail : ds.length ≤ fuel := by simpa using hf
        rw [packsAux,if_pos hk,Bool.or_eq_true]
        let z := a+d
        have hdir : z-a = d := by dsimp [z]; abel
        by_cases hz : z ∈ T
        · left
          have hzin := insert_subset (hT hz) hX
          have hfree := differenceBit_false hn ha hzin hm (hdis z hz)
          rw [hdir] at hfree
          simp only [hfree,Bool.not_false,Bool.true_and]
          have hup : TracksD (enlarged m d) a (insert z X) := by
            have h := tracksD_insert hm (hdis z hz)
            rw [hdir,show a-z = -d by dsimp [z]; abel] at h
            exact h
          have hnewdis (x : V) (hx : x ∈ T.erase z) : x ∉ insert z X := by
            exact fun h => (mem_insert.mp h).elim (mem_erase.mp hx).1
              (hdis x (mem_erase.mp hx).2)
          have hnewcover (x : V) (hx : x ∈ T.erase z) :
              x-a ∈ eligible (enlarged m d) ds := by
            obtain ⟨hneq,hxt⟩ := mem_erase.mp hx
            have hne : x-a ≠ d := fun e => hneq (sub_left_inj.mp (e.trans hdir.symm))
            have hmem := (List.mem_cons.mp (hcover x hxt)).resolve_left hne
            have hbit := differenceBit_false hn ha (insert_subset (hT hxt) hzin) hup (hnewdis x hx)
            simp [eligible,hmem,hbit]
          have hcnt := card_erase_of_mem hz
          have hs : (T.erase z).card = k := by omega
          exact ih hzin ((erase_subset _ _).trans hT) hnewdis hup hnewcover hs
            ((List.length_filter_le ..).trans htail)
        · right
          have hnewcover (x : V) (hx : x ∈ T) : x-a ∈ ds := by
            apply (List.mem_cons.mp (hcover x hx)).resolve_left
            intro he
            exact hz ((sub_left_inj.mp (he.trans hdir.symm)) ▸ hx)
          exact ih hX hT hdis hm hnewcover hsize htail

/-- Every collision-free full set passes a single-center packing check. The
prefix row tracks exactly its centered differences, and the global candidate
mask covers all points still needed for this completion. -/
theorem packs_of_completion {A W : Finset V} {a : V} {m pool : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ W) (hW : W ⊆ A) (hm : TracksD m a (W.erase a))
    (hp : pool < 2^330) (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    packs m (rot pool (-a).val) (A.card-W.card) = true := by
  have hX : W.erase a ⊆ A.erase a := erase_subset_erase _ hW
  have hT : A \ W ⊆ A.erase a := by
    intro x hx
    obtain ⟨hxA,hxW⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun e => hxW (e ▸ ha),hxA⟩
  have hdis (x : V) (hx : x ∈ A \ W) : x ∉ W.erase a :=
    fun h => (mem_sdiff.mp hx).2 ((mem_erase.mp h).2)
  apply aux_of_completion _ hn (hW ha) hX hT hdis hm _ (card_sdiff_of_subset hW) le_rfl
  intro x hx
  have hbit := differenceBit_false hn (hW ha) (insert_subset (hT hx) hX) hm (hdis x hx)
  have hpool : (x-a) ∈ maskSteps (rot pool (-a).val) := by
    rw [mem_maskSteps,testBit_rot _ hp,show x-a-(-a)=x by abel]
    exact hcover x hx
  simp [eligible,hpool,hbit]

theorem packs_of_bad {A W : Finset V} {a : V} {m pool : ℕ} (hA : Bad A)
    (ha : a ∈ W) (hW : W ⊆ A) (hm : TracksD m a (W.erase a))
    (hp : pool < 2^330) (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    packs m (rot pool (-a).val) (9-W.card) = true := by
  simpa only [hA.1] using packs_of_completion hA.2.2.2.2 ha hW hm hp hcover

#print axioms packs_of_completion
#print axioms packs_of_bad

/-- An absolute-coordinate row stores the centered difference at bit (a+d). -/
def TracksAbsolute (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^330 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X (z-a)

theorem tracksAbsolute_rotate {m : ℕ} {a : V} {X : Finset V} (hm : TracksD m a X) :
    TracksAbsolute (rot m a.val) a X :=
  ⟨rot_lt m hm.1 a, fun z => (testBit_rot m hm.1 a z) ▸ hm.2 (z-a)⟩

theorem tracksAbsolute_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksAbsolute m a X) (hx : x ∉ X) :
    TracksAbsolute (enlarged m (x-a)) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _),?_⟩
  intro z
  simp only [enlarged,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ hm.1,hm.2]
  rw [difference_insert hx]
  rw [show z-(x-a)-a = z-a-(x-a) by abel,show z-(-(x-a))-a = z-a-(a-x) by abel]

theorem absolute_bit_false {m : ℕ} {a x : V} {A X : Finset V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hin : insert x X ⊆ A.erase a) (hm : TracksAbsolute m a X) (hx : x ∉ X) :
    m.testBit x.val = false := by
  have hrel : TracksD (rot m (-a).val) a X := by
    refine ⟨rot_lt m hm.1 _,?_⟩
    intro z
    rw [testBit_rot m hm.1,hm.2,show z-(-a)-a=z by abel]
  have he := differenceBit_false hn ha hin hrel hx
  simpa only [testBit_rot m hm.1,show x-a-(-a)=x by abel] using he

abbrev FixedRow := V × ℕ

def RowsTrack (rs : List FixedRow) (W : Finset V) : Prop :=
  ∀ r ∈ rs, r.1 ∈ W ∧ TracksAbsolute r.2 r.1 (W.erase r.1)

def allowed (rs : List FixedRow) (x : V) : Bool :=
  rs.all fun r => !r.2.testBit x.val

def advanceRows (rs : List FixedRow) (x : V) : List FixedRow :=
  rs.map fun r => (r.1,enlarged r.2 (x-r.1))

theorem allowed_of_completion {A W : Finset V} {rs : List FixedRow} (hn : ¬ Collision A)
    (hW : W ⊆ A) (hr : RowsTrack rs W) {x : V} (hx : x ∈ A) (hf : x ∉ W) :
    allowed rs x = true := by
  apply List.all_eq_true.mpr
  intro r h
  obtain ⟨ha,hm⟩ := hr r h
  have hin : insert x (W.erase r.1) ⊆ A.erase r.1 := insert_subset
    (mem_erase.mpr ⟨fun e => hf (e ▸ ha),hx⟩) (erase_subset_erase _ hW)
  simp [absolute_bit_false hn (hW ha) hin hm (fun h => hf (mem_erase.mp h).2)]

theorem advanceRows_tracks {W : Finset V} {rs : List FixedRow} (hr : RowsTrack rs W)
    {x : V} (hx : x ∉ W) : RowsTrack (advanceRows rs x) (insert x W) := by
  intro t ht
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha,hm⟩ := hr r hr'
  have hne : r.1 ≠ x := fun e => hx (e ▸ ha)
  refine ⟨mem_insert_of_mem ha,?_⟩
  simpa only [erase_insert_of_ne hne.symm] using
    tracksAbsolute_insert hm (fun h => hx (mem_erase.mp h).2)

/-- Fixed centers all see the same candidate at each stage. Only the given
rows are maintained. The selector certifies the common packing decision. -/
def fixedAux : ℕ → List FixedRow → List V → ℕ → Bool
  | 0, _, _, n => decide (n = 0)
  | _+1, _, _, 0 => true
  | _+1, _, [], _+1 => false
  | fuel+1, rs, x::xs, k+1 =>
    if k ≤ xs.length then
      let next := advanceRows rs x
      (allowed rs x && fixedAux fuel next (xs.filter (allowed next)) k) ||
        fixedAux fuel rs xs (k+1)
    else false

def fixedPacks (rs : List FixedRow) (pool n : ℕ) : Bool :=
  let xs := (maskSteps pool).filter (allowed rs)
  fixedAux xs.length rs xs n

private theorem fixedAux_of_completion (fuel : ℕ) {rs : List FixedRow} {xs : List V}
    {n : ℕ} {A W T : Finset V} (hn : ¬ Collision A) (hW : W ⊆ A) (hT : T ⊆ A)
    (hdis : ∀ x ∈ T, x ∉ W) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ T, x ∈ xs) (hsize : T.card = n) (hf : xs.length ≤ fuel) :
    fixedAux fuel rs xs n = true := by
  induction fuel generalizing rs xs n W T with
  | zero =>
    have hlen := completion_card_le T 0 xs (by simpa using hcover)
    have : n=0 := by omega
    simp [fixedAux,this]
  | succ fuel ih =>
    have hlen := completion_card_le T 0 xs (by simpa using hcover)
    cases n with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil => simp at hlen; simp [hlen] at hsize
      | cons x xs =>
        have hk : k ≤ xs.length := by simpa only [hsize,List.length_cons,Nat.add_le_add_iff_right] using hlen
        have htail : xs.length ≤ fuel := by simpa using hf
        rw [fixedAux,if_pos hk,Bool.or_eq_true]
        by_cases hx : x ∈ T
        · left
          have hfree := allowed_of_completion hn hW hr (hT hx) (hdis x hx)
          simp only [hfree,Bool.true_and]
          have hwin := insert_subset (hT hx) hW
          have hr' := advanceRows_tracks hr (hdis x hx)
          have hdis' (y : V) (hy : y ∈ T.erase x) : y ∉ insert x W :=
            fun h => (mem_insert.mp h).elim (mem_erase.mp hy).1 (hdis y (mem_erase.mp hy).2)
          have hcover' (y : V) (hy : y ∈ T.erase x) : y ∈ xs.filter (allowed (advanceRows rs x)) := by
            have hyT := (mem_erase.mp hy).2
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hcover y hyT)).resolve_left (mem_erase.mp hy).1,
              allowed_of_completion hn hwin hr' (hT hyT) (hdis' y hy)⟩
          have hc := card_erase_of_mem hx
          exact ih hwin ((erase_subset _ _).trans hT) hdis' hr' hcover' (by omega)
            ((List.length_filter_le ..).trans htail)
        · right
          exact ih hW hT hdis hr (fun y hy =>
            (List.mem_cons.mp (hcover y hy)).resolve_left (fun e => hx (e ▸ hy))) hsize htail

/-- Every collision-free completion passes the simultaneous relaxation for
any list of fixed centers with exact absolute-coordinate rows. -/
theorem fixedPacks_of_completion {rs : List FixedRow} {pool : ℕ} {A W : Finset V}
    (hn : ¬ Collision A) (hW : W ⊆ A) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    fixedPacks rs pool (A.card-W.card) = true := by
  have hT : A \ W ⊆ A := sdiff_subset
  have hf (x : V) (hx : x ∈ A \ W) : x ∉ W := (mem_sdiff.mp hx).2
  apply fixedAux_of_completion _ hn hW hT hf hr _ (card_sdiff_of_subset hW) le_rfl
  intro x hx
  exact List.mem_filter.mpr ⟨mem_maskSteps.mpr (hcover x hx),
    allowed_of_completion hn hW hr (hT hx) (hf x hx)⟩

theorem fixedPacks_of_bad {rs : List FixedRow} {pool : ℕ} {A W : Finset V}
    (hA : Bad A) (hW : W ⊆ A) (hr : RowsTrack rs W)
    (hcover : ∀ x ∈ A \ W, pool.testBit x.val = true) :
    fixedPacks rs pool (9-W.card) = true := by
  simpa only [hA.1] using fixedPacks_of_completion hA.2.2.2.2 hW hr hcover

/-- The two absolute rows for the initial pair `{0,g}`. -/
def pairRows (g : V) : List FixedRow :=
  let m := enlarged 1 g
  [(0,m),(g,rot m g.val)]

theorem pairRows_track {g : V} (hg : g ≠ 0) : RowsTrack (pairRows g) {0,g} := by
  have hfirst : TracksD (enlarged 1 g) 0 {g} := by
    simpa [enlarged] using tracksD_insert (x := g) (tracksD_empty 0) (notMem_empty _)
  have hsecond : TracksD (enlarged 1 g) g {0} := by
    simpa [enlarged,Nat.or_right_comm] using
      tracksD_insert (x := 0) (tracksD_empty g) (notMem_empty _)
  have e0 : ({0,g} : Finset V).erase 0 = {g} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have eg : ({0,g} : Finset V).erase g = {0} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  intro r hr
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · constructor
    · simp
    · change TracksAbsolute (enlarged 1 g) 0 (({0,g} : Finset V).erase 0)
      simpa only [e0,TracksAbsolute,TracksD,sub_zero] using hfirst
  · constructor
    · simp
    · change TracksAbsolute (rot (enlarged 1 g) g.val) g (({0,g} : Finset V).erase g)
      simpa only [eg] using tracksAbsolute_rotate hsecond

/-- A covered normalized bad nine-set forces the two-anchor search to find
seven further directions, even when no new centers are ever created. -/
theorem two_anchors_of_bad {g : V} {pool : ℕ} {A : Finset V} (hg : g ≠ 0)
    (hA : Bad A) (hgA : g ∈ A)
    (hcover : ∀ x ∈ A \ {0,g}, pool.testBit x.val = true) :
    fixedPacks (pairRows g) pool 7 = true := by
  have hW : ({0,g} : Finset V) ⊆ A :=
    insert_subset hA.2.1 (singleton_subset_iff.mpr hgA)
  simpa [hg,hg.symm] using fixedPacks_of_bad hA hW (pairRows_track hg) hcover

#print axioms tracksAbsolute_insert
#print axioms fixedPacks_of_completion
#print axioms fixedPacks_of_bad
#print axioms two_anchors_of_bad
end Mod330.Packing
