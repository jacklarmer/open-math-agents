import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @jacklarmer. Finite projection-collision proof for ZMod 330.

-- AxisEncoding
section
namespace Mod330.AxisProfiles

abbrev R := ZMod 110

def entries : List (ℕ × R) :=
  [(1,0), (2,5), (4,11), (8,15), (16,25), (32,33), (64,35), (128,45),
   (256,55), (512,65), (1024,75), (2048,77), (4096,85), (8192,95),
   (16384,99), (32768,105)]

def decode (mask : ℕ) : Finset R :=
  ((entries.filter fun p => (mask &&& p.1) == p.1).map Prod.snd).toFinset

def pool : List ℕ := (entries.drop 2).map Prod.fst

def profile (l : List ℕ) : ℕ := l.foldr (· ||| ·) 3

private theorem mem_decode {m : ℕ} {x : R} :
    x ∈ decode m ↔ ∃ p ∈ entries, (m &&& p.1) = p.1 ∧ p.2 = x := by
  simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  grind

theorem decode_mono {m s : ℕ} (h : (m &&& s) = s) : decode s ⊆ decode m := by
  intro x hx
  obtain ⟨p,hp,hb,rfl⟩ := mem_decode.mp hx
  apply mem_decode.mpr
  refine ⟨p,hp,?_,rfl⟩
  calc m &&& p.1 = m &&& (s &&& p.1) := by rw [hb]
       _ = p.1 := by rw [← Nat.land_assoc,h,hb]

private theorem single_bit (m n i : ℕ) :
    ((m ||| n) &&& 2^i) = 2^i ↔ (m &&& 2^i) = 2^i ∨ (n &&& 2^i) = 2^i := by
  simp only [Nat.and_two_pow, Nat.testBit_or]
  cases m.testBit i <;> cases n.testBit i <;> simp

private theorem decode_union (m n : ℕ) : decode (m ||| n) = decode m ∪ decode n := by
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

private theorem profile_subset {A : Finset R} (h0 : (0:R) ∈ A) (h5 : (5:R) ∈ A)
    (l : List (ℕ × R)) (hv : ∀ p ∈ l, p ∈ entries ∧ p.2 ∈ A) :
    decode (profile (l.map Prod.fst)) ⊆ A := by
  have single : entries.all (fun p => decide (decode p.1 = {p.2})) = true := by decide
  induction l with
  | nil =>
    have h : decode (profile []) = {(0:R), 5} := by decide
    change decode (profile []) ⊆ A
    rw [h]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h5)
  | cons p ps ih =>
    change decode (p.1 ||| profile (ps.map Prod.fst)) ⊆ A
    rw [decode_union, of_decide_eq_true (List.all_eq_true.mp single p (hv p (by simp)).1)]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hv p (by simp)).2)
      (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

theorem exists_profile {A : Finset R} (hsub : A ⊆ (entries.map Prod.snd).toFinset)
    (h0 : 0 ∈ A) (h5 : 5 ∈ A) (hc : A.card = 9) :
    ∃ l ∈ pool.sublistsLen 7, decode (profile l) ⊆ A := by
  let t := entries.drop 2
  let keep := t.filter (fun p => decide (p.2 ∈ A))
  have below : keep.Sublist t := List.filter_sublist
  have rest : entries = (1,0) :: (2,5) :: t := rfl
  have exclude : (0:R) ∉ t.map Prod.snd ∧ (5:R) ∉ t.map Prod.snd := by decide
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

end Mod330.AxisProfiles
end

-- AxisData
section
namespace Mod330.AxisProfiles

def subsetSum (a : R) (S : Finset R) : R := ∑ x ∈ S, (x-a)

structure Witness where
  support : ℕ
  center : R
  residue : R
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

def Witness.parts (w : Witness) : Finset (Finset R) :=
  {decode w.p, decode w.q, decode w.r, decode w.s}

def Witness.Valid (w : Witness) : Prop :=
  w.center ∈ decode w.support ∧ w.parts.card = 4 ∧
    ∀ S ∈ w.parts, S ⊆ (decode w.support).erase w.center ∧ subsetSum w.center S = w.residue

instance (w : Witness) : Decidable w.Valid := by unfold Witness.Valid; infer_instance

-- Each row specifies four distinct subsets with the same centered sum.
def witnesses : List Witness := [
  ⟨218, 25, 0, 0, 72, 130, 202⟩,
  ⟨722, 35, 0, 0, 144, 514, 658⟩,
  ⟨842, 35, 0, 0, 264, 514, 778⟩,
  ⟨922, 5, 60, 144, 264, 512, 912⟩,
  ⟨1114, 75, 0, 0, 24, 66, 90⟩,
  ⟨1434, 5, 70, 152, 272, 1024, 1424⟩,
  ⟨1480, 45, 0, 0, 320, 1032, 1352⟩,
  ⟨1490, 5, 70, 192, 272, 1024, 1424⟩,
  ⟨1562, 15, 0, 0, 18, 1536, 1554⟩,
  ⟨1729, 0, 0, 0, 640, 1088, 1728⟩,
  ⟨1802, 65, 0, 0, 10, 1280, 1290⟩,
  ⟨1874, 5, 70, 272, 1024, 1616, 1792⟩,
  ⟨1922, 5, 0, 0, 768, 1152, 1920⟩,
  ⟨2234, 15, 0, 0, 18, 2208, 2226⟩,
  ⟨2418, 55, 60, 2, 80, 2082, 2160⟩,
  ⟨2474, 55, 60, 2, 136, 2082, 2216⟩,
  ⟨2675, 0, 65, 82, 512, 2162, 2592⟩,
  ⟨2721, 0, 0, 0, 640, 2080, 2720⟩,
  ⟨2858, 5, 0, 0, 768, 2088, 2856⟩,
  ⟨3169, 0, 0, 0, 1088, 2080, 3168⟩,
  ⟨3378, 55, 80, 16, 1026, 2096, 3106⟩,
  ⟨4378, 15, 0, 0, 18, 4352, 4370⟩,
  ⟨4490, 85, 0, 0, 136, 258, 394⟩,
  ⟨4546, 45, 0, 0, 320, 4098, 4418⟩,
  ⟨4698, 5, 90, 536, 576, 4104, 4696⟩,
  ⟨4746, 65, 0, 0, 10, 4224, 4234⟩,
  ⟨4753, 0, 0, 0, 640, 4112, 4752⟩,
  ⟨4930, 5, 0, 0, 768, 4160, 4928⟩,
  ⟨5201, 0, 0, 0, 1088, 4112, 5200⟩,
  ⟨5258, 45, 0, 0, 1032, 4098, 5130⟩,
  ⟨5266, 25, 0, 0, 130, 5120, 5250⟩,
  ⟨5450, 5, 80, 320, 1032, 4096, 5192⟩,
  ⟨5698, 75, 0, 0, 66, 4608, 4674⟩,
  ⟨5906, 5, 20, 16, 784, 1536, 4352⟩,
  ⟨6193, 0, 0, 0, 2080, 4112, 6192⟩,
  ⟨6250, 5, 0, 0, 2088, 4160, 6248⟩,
  ⟨6498, 55, 90, 64, 2144, 4098, 6178⟩,
  ⟨7331, 0, 50, 130, 2210, 5120, 7200⟩,
  ⟨7458, 55, 0, 0, 2080, 5122, 7202⟩,
  ⟨7714, 75, 0, 0, 2082, 4608, 6690⟩,
  ⟨8346, 15, 0, 0, 18, 8320, 8338⟩,
  ⟨8538, 5, 30, 24, 64, 8272, 8448⟩,
  ⟨8650, 15, 20, 64, 130, 8384, 8514⟩,
  ⟨8656, 95, 0, 0, 192, 272, 464⟩,
  ⟨8778, 65, 0, 0, 10, 8256, 8266⟩,
  ⟨8841, 0, 0, 0, 640, 8200, 8840⟩,
  ⟨8978, 5, 0, 0, 768, 8208, 8976⟩,
  ⟨9154, 5, 90, 384, 576, 8192, 8960⟩,
  ⟨9289, 0, 0, 0, 1088, 8200, 9288⟩,
  ⟨9362, 5, 0, 0, 1152, 8208, 9360⟩,
  ⟨9410, 95, 0, 0, 192, 1026, 1218⟩,
  ⟨9490, 95, 0, 0, 272, 1026, 1298⟩,
  ⟨9538, 75, 0, 0, 66, 8448, 8514⟩,
  ⟨9610, 5, 100, 392, 8200, 9352, 9472⟩,
  ⟨9738, 95, 0, 0, 520, 1026, 1546⟩,
  ⟨9810, 5, 90, 576, 1040, 8192, 8784⟩,
  ⟨10281, 0, 0, 0, 2080, 8200, 10280⟩,
  ⟨10467, 0, 35, 64, 2144, 8322, 10402⟩,
  ⟨10658, 55, 100, 128, 2208, 8194, 10274⟩,
  ⟨11042, 55, 0, 0, 2080, 8706, 10786⟩,
  ⟨11810, 95, 0, 0, 1026, 2592, 3618⟩,
  ⟨12313, 0, 0, 0, 4112, 8200, 12312⟩,
  ⟨12370, 5, 0, 0, 4160, 8208, 12368⟩,
  ⟨12490, 5, 10, 8, 4168, 4224, 8256⟩,
  ⟨12616, 35, 0, 0, 264, 12288, 12552⟩,
  ⟨12690, 5, 0, 0, 400, 8208, 12544⟩,
  ⟨12866, 35, 0, 0, 514, 12288, 12802⟩,
  ⟨13066, 5, 90, 4104, 4872, 8192, 8960⟩,
  ⟨13186, 5, 40, 128, 896, 8704, 12672⟩,
  ⟨13570, 85, 0, 0, 258, 9216, 9474⟩,
  ⟨13840, 25, 0, 0, 5120, 8704, 13824⟩,
  ⟨13954, 5, 40, 128, 5120, 8704, 9856⟩,
  ⟨16542, 15, 0, 0, 18, 16516, 16534⟩,
  ⟨16726, 55, 60, 2, 80, 16390, 16468⟩,
  ⟨16782, 55, 60, 2, 136, 16390, 16524⟩,
  ⟨16983, 0, 65, 82, 512, 16470, 16900⟩,
  ⟨17029, 0, 0, 0, 640, 16388, 17028⟩,
  ⟨17166, 5, 0, 0, 768, 16396, 17164⟩,
  ⟨17477, 0, 0, 0, 1088, 16388, 17476⟩,
  ⟨17686, 55, 80, 16, 1026, 16404, 17414⟩,
  ⟨18469, 0, 0, 0, 2080, 16388, 18468⟩,
  ⟨20501, 0, 0, 0, 4112, 16388, 20500⟩,
  ⟨20558, 5, 0, 0, 4160, 16396, 20556⟩,
  ⟨20806, 55, 90, 64, 4098, 16452, 20486⟩,
  ⟨21639, 0, 50, 130, 5120, 16518, 21508⟩,
  ⟨21766, 55, 0, 0, 5122, 16388, 21510⟩,
  ⟨22022, 75, 0, 0, 4608, 16390, 20998⟩,
  ⟨24589, 0, 0, 0, 8200, 16388, 24588⟩,
  ⟨24775, 0, 35, 64, 8322, 16452, 24710⟩,
  ⟨24966, 55, 100, 128, 8194, 16516, 24582⟩,
  ⟨25350, 55, 0, 0, 8706, 16388, 25094⟩,
  ⟨26118, 95, 0, 0, 1026, 16900, 17926⟩,
  ⟨32858, 15, 0, 0, 18, 32832, 32850⟩,
  ⟨33170, 25, 0, 0, 130, 33024, 33154⟩,
  ⟨33226, 5, 40, 72, 128, 32904, 33024⟩,
  ⟨33306, 65, 0, 0, 10, 32784, 32794⟩,
  ⟨33411, 0, 0, 0, 640, 32770, 33410⟩,
  ⟨33618, 5, 100, 336, 32768, 33360, 33536⟩,
  ⟨33859, 0, 0, 0, 1088, 32770, 33858⟩,
  ⟨33930, 5, 0, 0, 1152, 32776, 33928⟩,
  ⟨34074, 5, 10, 8, 1280, 32784, 34056⟩,
  ⟨34576, 65, 0, 0, 1280, 32784, 34064⟩,
  ⟨34851, 0, 0, 0, 2080, 32770, 34850⟩,
  ⟨36883, 0, 0, 0, 4112, 32770, 36882⟩,
  ⟨36938, 5, 0, 0, 4160, 32776, 36936⟩,
  ⟨37634, 85, 0, 0, 258, 33280, 33538⟩,
  ⟨38154, 5, 10, 8, 1280, 34056, 37120⟩,
  ⟨38274, 5, 40, 128, 5120, 33024, 34176⟩,
  ⟨38410, 5, 70, 520, 1024, 33800, 36864⟩,
  ⟨40971, 0, 0, 0, 8200, 32770, 40970⟩,
  ⟨41170, 5, 20, 16, 8320, 32832, 41040⟩,
  ⟨41298, 5, 20, 16, 32832, 41040, 41216⟩,
  ⟨41346, 105, 0, 0, 384, 8194, 8578⟩,
  ⟨41538, 105, 0, 0, 576, 8194, 8770⟩,
  ⟨42002, 105, 0, 0, 1040, 8194, 9234⟩,
  ⟨42754, 5, 100, 9472, 32768, 33536, 42496⟩,
  ⟨45186, 45, 0, 0, 4098, 40960, 45058⟩,
  ⟨45378, 5, 20, 4352, 32832, 41216, 45376⟩,
  ⟨46082, 95, 0, 0, 1026, 36864, 37890⟩,
  ⟨49159, 0, 0, 0, 16388, 32770, 49158⟩
]

end Mod330.AxisProfiles
end

-- AxisRows
section
namespace Mod330.AxisProfiles

def rowTest (w : Witness) : Bool :=
  decide (w.center ∈ decode w.support) && decide (w.parts.card = 4) &&
  [w.p,w.q,w.r,w.s].all (fun m =>
    decide (decode m ⊆ (decode w.support).erase w.center) &&
    decide (subsetSum w.center (decode m) = w.residue))

theorem rowTest_sound {w : Witness} (h : rowTest w = true) : w.Valid := by
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro S hs
  have good (m) (hm : m ∈ [w.p,w.q,w.r,w.s]) := List.all_eq_true.mp h.2 m hm
  simp only [Witness.parts, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    first
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.p (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.q (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.r (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.s (by simp)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verified_rows : witnesses.all rowTest = true := by decide +kernel


end Mod330.AxisProfiles
end

-- AxisCover
section
namespace Mod330.AxisProfiles

def covered (l : List ℕ) : Bool :=
  let m := profile l
  witnesses.any fun w => (m &&& w.support) == w.support

def checkAlignment : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l :: ls, j :: js =>
      (match witnesses[j]? with
       | some w => (profile l &&& w.support) == w.support
       | none => false) && checkAlignment ls js
  | _, _ => false

private theorem matches_sound {ls : List (List ℕ)} {js : List ℕ} (h : checkAlignment ls js = true) :
    ls.all covered = true := by
  induction ls generalizing js with
  | nil => simp
  | cons l ls ih =>
    cases js with
    | nil => simp [checkAlignment] at h
    | cons j js =>
      simp only [checkAlignment, Bool.and_eq_true] at h
      obtain ⟨hj, hs⟩ := h
      simp only [List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih hs⟩
      cases eqj : witnesses[j]? with
      | none => simp [eqj] at hj
      | some w =>
        apply List.any_eq_true.mpr
        exact ⟨w,List.mem_of_getElem? eqj,by simpa only [eqj] using hj⟩

-- One witness index per seven-element sublist, in Mathlib's sublist order.
def selectors : List ℕ := List.flatten [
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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verified_cover : (pool.sublistsLen 7).all covered = true :=
  matches_sound (js := selectors) (by decide +kernel)


end Mod330.AxisProfiles
end

-- AxisProfiles
section
namespace Mod330.AxisProfiles

theorem exists_witness {l : List ℕ} (hl : l ∈ pool.sublistsLen 7) :
    ∃ w : Witness, w.Valid ∧ (profile l &&& w.support) = w.support := by
  have h := List.all_eq_true.mp verified_cover l hl
  obtain ⟨w, hw, test⟩ := List.any_eq_true.mp h
  exact ⟨w, rowTest_sound (List.all_eq_true.mp verified_rows w hw), beq_iff_eq.mp test⟩

end Mod330.AxisProfiles
end

-- Basic
section
/-!
The finite problem and its earlier numerical evidence are described in parent-board
notes 596467 and 610354. The present definitions isolate the centered collision
needed by the registered modulus-330 child.
-/

namespace Mod330

abbrev V := ZMod 330

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

def CapacityViolation (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
    330 / d < ((A.erase a).powerset.filter fun S => (centeredSum a S).val % d = r).card

theorem collision_violation {A : Finset V} (h : Collision A) : CapacityViolation A := by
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

end Mod330
end

-- CapacityIff
section
namespace Mod330

/-- Overfilling a residue class modulo a divisor forces two distinct centered
subset sums to agree modulo 330. The quotient of the representative by the
divisor distinguishes all different representatives in one residue class. -/
theorem violation_collision {A : Finset V} (h : CapacityViolation A) : Collision A := by
  rcases h with ⟨a, ha, d, hd, hdvd, r, _, hcount⟩
  let bucket := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  let quotient := fun S : Finset V => (centeredSum a S).val / d
  have hlarge : (Finset.range (330 / d)).card < bucket.card := by
    simpa only [Finset.card_range] using hcount
  have hmaps : Set.MapsTo quotient (bucket : Set (Finset V))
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

theorem capacityViolation_iff_collision {A : Finset V} : CapacityViolation A ↔ Collision A :=
  ⟨violation_collision, collision_violation⟩


end Mod330
end

-- AxisLift
section
namespace Mod330

/-- Projection from the original group to the quotient of order 110. -/
def axisProj : V →+* ZMod 110 := ZMod.castHom (by decide : 110 ∣ 330) (ZMod 110)

theorem axisProj_val (z : V) : (axisProj z).val = z.val % 110 := by
  rw [show axisProj z = (z.val : ZMod 110) by rw [axisProj, ZMod.castHom_apply, ZMod.cast_eq_val]]
  exact ZMod.val_natCast _ _

def axisCentered (a : ZMod 110) (S : Finset (ZMod 110)) : ZMod 110 :=
  ∑ x ∈ S, (x-a)

/-- Every projected fiber has at most three subsets. Choose one preimage of
each point in the projected set so that this also works for noninjective projections. -/
theorem axis_fiber_le_three {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (r : ZMod 110) :
    (((A.image axisProj).erase a).powerset.filter fun S => axisCentered a S = r).card ≤ 3 := by
  classical
  let pick (y : ZMod 110) : V :=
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
  apply Finset.card_le_card_of_surjOn (fun T : Finset V => T.image axisProj)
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
      unfold centeredSum axisCentered
      rw [map_sum]
      change (∑ x ∈ S.image pick, axisProj (x-pick a)) = _
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [map_sub, (hp (hm hx)).2, (hp ha).2]
      · intro x hx y hy heq
        exact ((hp (hm hx)).2.symm.trans (congrArg axisProj heq)).trans (hp (hm hy)).2
    rw [← axisProj_val, hsum, hr]

/-- Four distinct projected subsets with the same centered sum exclude a
collision-free lift. The subsets may lie in any part of the projected profile. -/
theorem axis_four_subsets {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (S : Fin 4 → Finset (ZMod 110))
    (hi : Function.Injective S) (hsub : ∀ i, S i ⊆ (A.image axisProj).erase a)
    (heq : ∀ i, axisCentered a (S i) = axisCentered a (S 0)) : False := by
  let r := axisCentered a (S 0)
  let bucket := ((A.image axisProj).erase a).powerset.filter fun T => axisCentered a T = r
  have four : (Finset.univ : Finset (Fin 4)).card ≤ bucket.card := by
    apply Finset.card_le_card_of_injOn S
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub i), heq i⟩
    · exact hi.injOn
  have cap : bucket.card ≤ 3 := axis_fiber_le_three hA ha r
  simp only [Finset.card_univ, Fintype.card_fin] at four
  omega

end Mod330
end

-- CrossGridCore
section
namespace Mod330

/-- If five points each meet every handle in a row or a column, and at most two
points occupy each cell, two handles in different cells force a common axis. -/
theorem cross_grid_axis_of_pair {α : Type*} {E O : Finset α} (row col : α → ℕ)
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


end Mod330
end

-- GridArithmetic
section
namespace Mod330

/-- Reading a difference modulo a divisor of 330 tests equality of the two coordinates. -/
theorem grid_sub_mod_iff (x y : V) {d : ℕ} [NeZero d] (hd : d ∣ 330) :
    (y-x).val % d = 0 ↔ x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have v (a : V) : (f a).val = a.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [← v, ← v, ← v, map_sub]
  rw [← ZMod.val_zero (n := d)]
  rw [(ZMod.val_injective d).eq_iff, (ZMod.val_injective d).eq_iff, sub_eq_zero, eq_comm]

private theorem odd_gcd_5_or_11 : ∀ k : Fin 330, k.val % 2 = 1 →
    5 ≤ k.val.gcd 330 → k.val % 5 = 0 ∨ k.val % 11 = 0 := by
  decide +kernel

/-- Opposite parity and a gcd of at least five force agreement in one grid coordinate. -/
theorem grid_cross_agree (x y : V) (hpar : x.val % 2 ≠ y.val % 2)
    (hmin : 5 ≤ (y-x).val.gcd 330) :
    x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
  have hodd : (y-x).val % 2 ≠ 0 := fun h => hpar ((grid_sub_mod_iff x y (by decide)).mp h)
  exact (odd_gcd_5_or_11 ⟨_, (y-x).val_lt⟩ (by change (y-x).val % 2 = 1; omega) hmin).imp
    (grid_sub_mod_iff x y (by decide)).mp (grid_sub_mod_iff x y (by decide)).mp

/-- One common grid cell fixes the residue modulo 55. -/
theorem grid_same_55 (x y : V) (h5 : x.val % 5 = y.val % 5)
    (h11 : x.val % 11 = y.val % 11) : x.val % 55 = y.val % 55 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 11)).mp ⟨h5, h11⟩

/-- Adding agreement of parity fixes the residue modulo 110. -/
theorem grid_same_110 (x y : V) (h2 : x.val % 2 = y.val % 2)
    (h5 : x.val % 5 = y.val % 5) (h11 : x.val % 11 = y.val % 11) :
    x.val % 110 = y.val % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 55)).mp
    ⟨h2, grid_same_55 x y h5 h11⟩

end Mod330
end

-- Capacity
section
open Finset

namespace Mod330Capacity

private theorem recover_left {α : Type*} [DecidableEq α] {U V B C : Finset α}
    (hu : U ⊆ B) (hv : V ⊆ C) (hd : Disjoint B C) : (U ∪ V) ∩ B = U := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact (disjoint_left.mp hd hx (hv h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

/-- Adding any subset of zero-weight elements preserves the fiber. -/
theorem zero_block_fiber {α G : Type*} [DecidableEq α] [AddCommMonoid G] [DecidableEq G]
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

/-- If the remaining subsets outnumber the rounded-down capacities,
some projected sum exceeds its prescribed capacity. -/
theorem overflow_of_zero_block {α G : Type*} [DecidableEq α] [AddCommMonoid G]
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

/-- A partial coset block certifies the exact overflow in the registered 330-residue leaf.
Only the anchor and the indicated elements of the full nine-point set are needed. -/
theorem overflow_330 (A B : Finset (ZMod 330)) (a : ZMod 330) (d : ℕ)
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

/-- A residue-class count on any prefix rules out every nine-element extension
as soon as the numerical capacity test succeeds. -/
theorem prefix_overflow_330 (A U : Finset (ZMod 330)) (d b t : ℕ)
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


end Mod330Capacity
end

-- RowCount
section
namespace Mod330

private theorem filtered_row_card (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => decide (P z.1)).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => P x.val).card := by
  rw [hn.card_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro z hz
  simp only [Function.comp_apply, ZMod.val_natCast_of_lt (hb z hz)]

theorem row_count_le (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ)) (A : Finset V)
    (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A) :
    (rows.filter fun z => decide (P z.1)).length ≤ (A.filter fun x => P x.val).card := by
  rw [filtered_row_card P rows hn (fun z hz => (hmem z hz).1)]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact (hmem z hz).2

/-- A fresh point satisfying the predicate leaves one slot beyond every qualifying row. -/
theorem row_count_lt_of_fresh (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (A : Finset V) {b : V} (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map fun z => (z.1 : V)).toFinset) (hPb : P b.val) :
    (rows.filter fun z => decide (P z.1)).length < (A.filter fun x => P x.val).card := by
  have bound := row_count_le P rows (A.erase b) hn (by
    intro z hz
    refine ⟨(hmem z hz).1, Finset.mem_erase.mpr ⟨?_, (hmem z hz).2⟩⟩
    exact fun he => hfresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, he⟩)))
  have erased : ((A.erase b).filter fun x => P x.val) = (A.filter fun x => P x.val).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [erased] at bound
  have mem : b ∈ A.filter (fun x => P x.val) := Finset.mem_filter.mpr ⟨hb, hPb⟩
  exact lt_of_le_of_lt bound (Finset.card_erase_lt_of_mem mem)

namespace Pruning

theorem row_count_eq (rows : List (ℕ × ℕ)) (d r : ℕ)
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => z.1 % d == r).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => x.val % d = r).card := by
  rw [← filtered_row_card (fun n => n % d = r) rows hn hb]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  by_cases h : z.1 % d = r <;> simp [h]

end Pruning
end Mod330
end

-- Pruning
section
namespace Mod330.Pruning

def residueCount (rows : List (ℕ × ℕ)) (d r : ℕ) : ℕ :=
  (rows.filter fun z => decide (z.1 % d = r)).length

def limits : List (ℕ × ℕ) := [(110,1), (30,2), (55,2), (15,3), (22,3), (11,4)]

/-- Test the parity normalization and the six residue bounds before adding a row. -/
def eligible (g : ℕ) (rows : List (ℕ × ℕ)) (b : ℕ) : Bool :=
  (if b % 2 = 0 then decide (residueCount rows 2 0 < 4)
   else decide (g ≤ b.gcd 330)) &&
  limits.all (fun p => decide (residueCount rows p.1 (b % p.1) < p.2))

private theorem valid_limits (p : ℕ × ℕ) (hp : p ∈ limits) :
    0 < p.1 ∧ p.1 ∣ 330 ∧ p.1 * ((330 / p.1) / 2 ^ p.2) < 2 ^ (8 - p.2) := by
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The six residue classes each admit at most the indicated number of points. -/
theorem bad_residue_bound {A : Finset V} (hA : Bad A) (p : ℕ × ℕ)
    (hp : p ∈ limits) (r : ℕ) : (A.filter fun x => x.val % p.1 = r).card ≤ p.2 := by
  by_contra! hcount
  obtain ⟨hd, hdiv, hnum⟩ := valid_limits p hp
  have h := Mod330Capacity.prefix_overflow_330 A A p.1 r p.2 hA.1
    (fun _ hx => hx) hd hdiv hcount hnum
  exact hA.2.2.2.2 (violation_collision h)

/-- Every fresh member of a normalized bad set passes the Boolean pruning tests. -/
theorem eligible_of_bad {A : Finset V} {b : V} {g : ℕ} {rows : List (ℕ × ℕ)}
    (hA : Bad A) (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330)
    (hnodup : (rows.map (fun z => (z.1 : V))).Nodup)
    (hbound : ∀ z ∈ rows, z.1 < 330)
    (hrows : (rows.map (fun z => (z.1 : V))).toFinset ⊆ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map (fun z => (z.1 : V))).toFinset) :
    eligible g rows b.val = true := by
  have hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A := by
    intro z hz
    exact ⟨hbound z hz, hrows (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))⟩
  unfold eligible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · split
    next he =>
      apply decide_eq_true
      exact lt_of_lt_of_le
        (row_count_lt_of_fresh (P := fun n => n % 2 = 0) (rows := rows)
          (A := A) (b := b) hnodup hmem hb hfresh he) heven
    next ho =>
      exact decide_eq_true (hmin b hb (by omega))
  · apply List.all_eq_true.mpr
    intro p hp
    apply decide_eq_true
    exact lt_of_lt_of_le
      (row_count_lt_of_fresh (P := fun n => n % p.1 = b.val % p.1) (rows := rows)
        (A := A) (b := b) hnodup hmem hb hfresh rfl)
      (bad_residue_bound hA p hp _)


end Mod330.Pruning
end

-- GridCapacity
section
namespace Mod330

/-- The projected subset-sum capacity allows at most two points per class mod 55. -/
theorem grid_mod55_le_two {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 55 = r).card ≤ 2 :=
  Pruning.bad_residue_bound hB (55, 2) (by decide) r

/-- At modulus 110, the same capacity allows just one point in each class. -/
theorem grid_mod110_le_one {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 110 = r).card ≤ 1 :=
  Pruning.bad_residue_bound hB (110, 1) (by decide) r

theorem grid_same_mod110_eq {B : Finset V} (hB : Bad B) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (h : x.val % 110 = y.val % 110) : x = y :=
  Finset.card_le_one.mp (grid_mod110_le_one hB (y.val % 110)) x
    (Finset.mem_filter.mpr ⟨hx, h⟩) y (Finset.mem_filter.mpr ⟨hy, rfl⟩)

/-- Coordinates modulo 5 and 11 determine a single class modulo 55, so every
grid cell inherits the capacity bound even after restricting to a subset. -/
theorem grid_cell_le_two {B O : Finset V} (hB : Bad B) (hO : O ⊆ B) (r c : ℕ) :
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


end Mod330
end

-- GridClosure
section
namespace Mod330

/-- A generating set containing zero cannot occupy only one residue class
modulo a nontrivial divisor of 330. -/
theorem not_all_same_mod_of_generation {B : Finset V} {d c : ℕ}
    (hd : 1 < d) (hdvd : d ∣ 330) (h0 : 0 ∈ B)
    (htop : AddSubgroup.closure (B : Set V) = ⊤) :
    ¬ (∀ x ∈ B, x.val % d = c) := by
  intro hB
  have hc : 0 = c := by simpa using hB 0 h0
  let φ := ZMod.castHom hdvd (ZMod d)
  have hker : AddSubgroup.closure (B : Set V) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom hdvd (ZMod d) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr ((hB x hx).trans hc.symm)
  rw [htop] at hker
  have h1 := hker (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd, ZMod.val_zero] at hv
  omega

end Mod330
end

-- Generation
section
namespace Mod330

/-- Translating a generating set containing zero preserves generation after
scaling by a unit. Subtracting the image of zero recovers every scaled generator. -/
theorem affine_generation (A : Finset V) (u : Vˣ) (t : V)
    (hzero : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set V) = ⊤) :
    AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V) = ⊤ := by
  let K := AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V)
  let scale : V →+ V := {
    toFun := fun x => (u : V) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y }
  have image_mem (x : V) (hx : x ∈ A) : (u : V) * (x-t) ∈ K :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have cover : AddSubgroup.closure (A : Set V) ≤ K.comap scale := by
    apply (AddSubgroup.closure_le (K.comap scale)).mpr
    intro x hx
    change (u : V) * x ∈ K
    have h := K.sub_mem (image_mem x hx) (image_mem 0 hzero)
    convert h using 1
    ring
  rw [hgen] at cover
  apply top_unique
  intro y _
  have h := cover (show ((u⁻¹ : Vˣ) : V) * y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u : V) * (((u⁻¹ : Vˣ) : V) * y) ∈ K at h
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using h

end Mod330
end

-- Minority
section
namespace Mod330

private def parityMap : V →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 330) (ZMod 2)

private theorem val_parityMap (x : V) : (parityMap x).val = x.val % 2 := by
  rw [parityMap, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

/-- Multiplying by a unit preserves the two parity classes after recentering. -/
theorem unit_center_even_iff (u : Vˣ) (x t : V) :
    ((u : V) * (x-t)).val % 2 = 0 ↔ x.val % 2 = t.val % 2 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hu : parityMap (u : V) = 1 :=
    (h01 _).resolve_left (u.isUnit.map parityMap).ne_zero
  rw [← val_parityMap, ← val_parityMap, ← val_parityMap, map_mul, map_sub, hu, one_mul]
  change (parityMap x - parityMap t).val = (0 : ZMod 2).val ↔ _
  rw [(ZMod.val_injective 2).eq_iff, (ZMod.val_injective 2).eq_iff, sub_eq_zero]

/-- A generating nine-set containing zero meets both parity classes, and a pivot can
be chosen from a class of at most four elements. -/
theorem exists_minority_pivot {A : Finset V} (hA : Bad A) :
    ∃ t ∈ A, ∃ s ∈ A, t.val % 2 ≠ s.val % 2 ∧
      (A.filter fun x => x.val % 2 = t.val % 2).card ≤ 4 := by
  obtain ⟨hcard, hz, hgen, _, _⟩ := hA
  obtain ⟨b, hb, hodd⟩ : ∃ b ∈ A, b.val % 2 ≠ 0 := by
    by_contra! hall
    have hsub : AddSubgroup.closure (A : Set V) ≤ parityMap.toAddMonoidHom.ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change parityMap x = 0
      apply ZMod.val_injective 2
      rw [val_parityMap, hall x hx]
      rfl
    rw [hgen] at hsub
    have hone := hsub (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
    change parityMap 1 = 0 at hone
    simp at hone
  have hzero : (0 : V).val % 2 = 0 := by decide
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


end Mod330
end

-- NormalizeUnit
section
namespace Mod330

private lemma gcd_mod_value (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

/-- The gcd stratum of a residue is invariant under every unit. -/
theorem gcd_val_unit_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (z : ZMod n) :
    ((u : ZMod n) * z).val.gcd n = z.val.gcd n := by
  rw [ZMod.val_mul, gcd_mod_value]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

/-- Mathlib's unit-times-divisor decomposition has a unique divisor: the gcd. -/
theorem exists_unit_mul_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * z = (z.val.gcd n : ZMod n) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd n = d := by
    rw [hz, gcd_val_unit_mul, ZMod.val_natCast, gcd_mod_value, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

theorem exists_unit_mul_gcd330 (z : ZMod 330) :
    ∃ u : (ZMod 330)ˣ, (u : ZMod 330) * z = (z.val.gcd 330 : ZMod 330) :=
  exists_unit_mul_gcd z

theorem odd_nonunit_gcd330 {z : ZMod 330} (hodd : Odd z.val) (hunit : ¬ IsUnit z) :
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

end Mod330
end

-- Affine
section
namespace Mod330

def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem collision_map_of_difference (e : V ≃ V) (m : V)
    (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset V} (h : Collision A) :
    Collision (A.map e.toEmbedding) := by
  obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
  have center (X : Finset V) :
      centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
    simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

theorem affine_collision_iff (u : Vˣ) (t : V) (A : Finset V) :
    Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
  let e := affineEquiv u t
  constructor
  · intro h
    have he (x a : V) : e.symm x - e.symm a = (↑u⁻¹ : V) * (x-a) := by
      change _ * x + t - (_ * a + t) = _; ring
    have back := collision_map_of_difference e.symm _ he h
    have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp
    rwa [restore] at back
  · apply collision_map_of_difference e (u : V)
    intro x a
    change _ * (x-t) - _ * (a-t) = _; ring

theorem bad_affine {A : Finset V} (hA : Bad A) (u : Vˣ) {t : V} (ht : t ∈ A) :
    Bad (A.map (affineEquiv u t).toEmbedding) := by
  obtain ⟨hcard, hzero, hgen, hnon, hdis⟩ := hA
  let e := affineEquiv u t
  refine ⟨by rwa [Finset.card_map], ?_, ?_, ?_, fun h => hdis ((affine_collision_iff u t A).mp h)⟩
  · exact Finset.mem_map.mpr ⟨t, ht, by simp [affineEquiv]⟩
  · have same : A.map (affineEquiv u t).toEmbedding =
        A.image (fun x : V => (u : V) * (x-t)) := by
      ext z
      rw [Finset.mem_map, Finset.mem_image]
      constructor <;> rintro ⟨x, hx, eq⟩ <;> exact ⟨x, hx, eq⟩
    rw [same]
    exact affine_generation A u t hzero hgen
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change IsUnit ((u : V) * (y-t) - u * (x-t)) at hab
    rw [show (u : V) * (y-t) - u * (x-t) = u*(y-x) by ring] at hab
    exact hnon x hx y hy (isUnit_of_mul_isUnit_right hab)

theorem exists_normalized_bad {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B := by
  obtain ⟨t, ht, s, hs, hpar, hmin⟩ := exists_minority_pivot hA
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := by
      intro h
      exact hpar ((unit_center_even_iff 1 s t).mp (by simpa using h)).symm
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hmin using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · exact Finset.mem_map.mpr ⟨s, hs, hu⟩

end Mod330
end

-- AffineMin
section
namespace Mod330

/-- The odd anchor may be chosen with the least gcd among all odd residues
in the translated, scaled set. -/
theorem exists_normalized_bad_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        ∀ x ∈ B, x.val % 2 = 1 → g ≤ x.val.gcd 330 := by
  obtain ⟨t, ht, s₀, hs₀, hop, hcount⟩ := exists_minority_pivot hA
  let other := A.filter fun y => y.val % 2 ≠ t.val % 2
  have hother : other.Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, Ne.symm hop⟩⟩
  obtain ⟨s, hso, hleast⟩ :=
    Finset.exists_min_image other (fun y : V => (y-t).val.gcd 330) hother
  obtain ⟨hs, hpar⟩ := Finset.mem_filter.mp hso
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := fun h =>
      hpar ((unit_center_even_iff 1 s t).mp (by simpa using h))
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hcount using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · intro x hx hoddx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change ((u : V) * (y-t)).val % 2 = 1 at hoddx
    have hyo : y ∈ other := Finset.mem_filter.mpr ⟨hy, fun hp => by
      have hev := (unit_center_even_iff u y t).mpr hp
      omega⟩
    change (s-t).val.gcd 330 ≤ ((u : V) * (y-t)).val.gcd 330
    rw [gcd_val_unit_mul]
    exact hleast y hyo

end Mod330
end

-- GlobalPivot
section
namespace Mod330

/-- A lower bound for the gcd of every difference from an even to an odd point. -/
def CrossGcdMin (A : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y-x).val.gcd 330

theorem CrossGcdMin.at_zero {A : Finset V} {g : ℕ} (h : CrossGcdMin A g) (h0 : 0 ∈ A)
    {y : V} (hy : y ∈ A) (ho : y.val % 2 = 1) : g ≤ y.val.gcd 330 := by
  simpa using h 0 h0 (by decide) y hy ho

private theorem affine_same_parity_count (A : Finset V) (u : Vˣ) (t : V) :
    ((A.map (affineEquiv u t).toEmbedding).filter fun x => x.val % 2 = 0).card =
      (A.filter fun x => x.val % 2 = t.val % 2).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  exact and_congr_right fun _ => unit_center_even_iff u x t

private theorem affine_cross_from_pivot {A : Finset V} {g : ℕ} (u : Vˣ) (t : V)
    (least : ∀ x ∈ A, x.val % 2 = t.val % 2 →
      ∀ y ∈ A, y.val % 2 ≠ t.val % 2 → g ≤ (y-x).val.gcd 330) :
    CrossGcdMin (A.map (affineEquiv u t).toEmbedding) g := by
  intro a ha hea b hb hob
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  change ((u : V) * (x-t)).val % 2 = 0 at hea
  change ((u : V) * (y-t)).val % 2 = 1 at hob
  have hxp := (unit_center_even_iff u x t).mp hea
  have hyp : y.val % 2 ≠ t.val % 2 := fun h => by
    have := (unit_center_even_iff u y t).mpr h
    omega
  change g ≤ ((u : V) * (y-t) - u * (x-t)).val.gcd 330
  rw [show (u : V) * (y-t) - u * (x-t) = u * (y-x) by ring, gcd_val_unit_mul]
  exact least x hx hxp y hy hyp

/-- Centering at any even residue and scaling by any unit preserve the bound. -/
theorem crossGcdMin_recenter {B : Finset V} {g : ℕ} (h : CrossGcdMin B g)
    (u : Vˣ) {t : V} (ht : t.val % 2 = 0) :
    CrossGcdMin (B.map (affineEquiv u t).toEmbedding) g := by
  apply affine_cross_from_pivot
  intro x hx he y hy ho
  rw [ht] at he ho
  exact h x hx he y hy (by omega)

/-- Any even pivot whose selected opposite point maps to the same anchor gives
another normalized candidate with the original all-pairs bound. -/
theorem normalized_recenter_even {B : Finset V} {g : ℕ} {s t : V} {u : Vˣ}
    (hB : Bad B) (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (ht : t ∈ B) (htEven : t.val % 2 = 0)
    (hs : s ∈ B) (hu : (u : V) * (s-t) = (g : V)) :
    let B' := B.map (affineEquiv u t).toEmbedding
    Bad B' ∧ (B'.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (g : V) ∈ B' ∧
      CrossGcdMin B' g := by
  dsimp only
  refine ⟨bad_affine hB u ht, ?_, Finset.mem_map.mpr ⟨s, hs, hu⟩,
    crossGcdMin_recenter hmin u htEven⟩
  rwa [affine_same_parity_count, htEven]

/-- A single choice of normalization puts a globally least opposite-parity
difference at `g`, counting every pivot in the smaller parity class. -/
theorem exists_normalized_bad_global_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        CrossGcdMin B g := by
  obtain ⟨p, hp, q, hq, hop, hsmall⟩ := exists_minority_pivot hA
  let small := A.filter fun x => x.val % 2 = p.val % 2
  let other := A.filter fun y => y.val % 2 ≠ p.val % 2
  let pairs := small ×ˢ other
  have hne : pairs.Nonempty := ⟨(p,q), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_filter.mpr ⟨hq, hop.symm⟩⟩⟩
  obtain ⟨⟨t,s⟩, hpair, hleast⟩ :=
    Finset.exists_min_image pairs (fun z : V × V => (z.2-z.1).val.gcd 330) hne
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

end Mod330
end

-- CrossGrid
section
namespace Mod330

private theorem parity_split (B : Finset V) :
    (B.filter fun x => x.val % 2 = 0).card + (B.filter fun x => x.val % 2 = 1).card = B.card := by
  have eq : (B.filter fun x => ¬ x.val % 2 = 0) = B.filter fun x => x.val % 2 = 1 := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  simpa only [← eq] using B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)

/-- With opposite-parity gcds at least five, zero is the only possible even
residue. Two even residues would force a constant coordinate modulo 5 or 11
for the whole set, contrary to generation. -/
theorem cross_grid_even_singleton {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    B.filter (fun x => x.val % 2 = 0) = {0} := by
  classical
  let E := B.filter fun x => x.val % 2 = 0
  let O := B.filter fun x => x.val % 2 = 1
  have e0 : (0 : V) ∈ E := Finset.mem_filter.mpr ⟨hB.2.1, by decide⟩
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
  have parts (x : V) (hx : x ∈ B) : x ∈ E ∨ x ∈ O := by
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
    have diff : (0 : V).val % 5 ≠ b.val % 5 ∨ (0 : V).val % 11 ≠ b.val % 11 := by
      by_contra! heq
      apply hn
      exact grid_same_mod110_eq hB hbB hB.2.1 (grid_same_110 b 0 (by simpa using hbe)
        heq.1.symm heq.2.symm)
    obtain row | column := cross_grid_axis_of_pair (fun x : V => x.val % 5)
      (fun x : V => x.val % 11) hmany
      (grid_cell_le_two hB (Finset.filter_subset _ B)) hcross e0 hb diff
    · apply not_all_same_mod_of_generation (B := B) (d := 5) (c := (0 : V).val % 5)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (row.1 x) (row.2 x)
    · apply not_all_same_mod_of_generation (B := B) (d := 11) (c := (0 : V).val % 11)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (column.1 x) (column.2 x)
  · rintro rfl
    exact e0

theorem cross_grid_eight_odds {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    (B.filter fun x => x.val % 2 = 1).card = 8 := by
  have hsplit := parity_split B
  rw [cross_grid_even_singleton hB hEven hmin hg, Finset.card_singleton, hB.1] at hsplit
  omega


end Mod330
end

-- AxisEndpoint
section
namespace Mod330

open AxisProfiles

private theorem covered_axis_values : ∀ z : R,
    z.val % 2 = 1 → (z.val % 5 = 0 ∨ z.val % 11 = 0) →
      z ∈ (entries.map Prod.snd).toFinset := by decide +kernel

/-- The true normalized candidate projects to a nine-point profile containing
both anchors, with all eight nonzero points on the two admissible axes. -/
theorem projected_axis_profile {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) :
    let P := B.image axisProj
    P ⊆ (entries.map Prod.snd).toFinset ∧ (0 : R) ∈ P ∧ (5 : R) ∈ P ∧ P.card = 9 := by
  dsimp only
  have he := cross_grid_even_singleton hB heven hmin (by decide)
  refine ⟨?_, Finset.mem_image.mpr ⟨0, hB.2.1, map_zero _⟩,
    Finset.mem_image.mpr ⟨5, h5, by
      apply ZMod.val_injective 110
      exact (axisProj_val (5 : V)).trans (by decide)⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hxe : x.val % 2 = 0
    · have hz : x ∈ B.filter fun y => y.val % 2 = 0 := Finset.mem_filter.mpr ⟨hx, hxe⟩
      rw [he, Finset.mem_singleton] at hz
      rw [hz, map_zero]
      decide
    · have hxodd : x.val % 2 = 1 := by omega
      have hcoord := grid_cross_agree 0 x (by change 0 % 2 ≠ x.val % 2; omega)
        (hmin 0 hB.2.1 (by decide) x hx hxodd)
      apply covered_axis_values
      · rwa [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 110)]
      · rw [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 110),
          Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 110)]
        rcases hcoord with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  · rw [Finset.card_image_of_injOn]
    · exact hB.1
    · intro x hx y hy eq
      apply grid_same_mod110_eq hB hx hy
      simpa only [axisProj_val] using congrArg ZMod.val eq

private theorem axis_witness_impossible {B : Finset V} (hB : Bad B) (w : Witness)
    (hw : w.Valid) (hsub : decode w.support ⊆ B.image axisProj) : False := by
  obtain ⟨ha, hfour, hparts⟩ := hw
  have hcap := axis_fiber_le_three hB (hsub ha) w.residue
  have hle : w.parts.card ≤ (((B.image axisProj).erase w.center).powerset.filter
      fun S => axisCentered w.center S = w.residue).card := by
    apply Finset.card_le_card
    intro S hS
    obtain ⟨hs, hr⟩ := hparts S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hs.trans (Finset.erase_subset_erase w.center hsub)), hr⟩
  omega

/-- The normalized least opposite-parity gcd cannot be five. -/
theorem exclude_global_five {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) : False := by
  obtain ⟨hsub, hzero, hf, hc⟩ := projected_axis_profile hB heven h5 hmin
  obtain ⟨l, hl, hprofile⟩ := exists_profile hsub hzero hf hc
  obtain ⟨w, hw, hmask⟩ := exists_witness hl
  exact axis_witness_impossible hB w hw ((decode_mono hmask).trans hprofile)

end Mod330
end

-- LargeRootArithmetic
section
namespace Mod330

private theorem odd_gcd_cases : ∀ k : Fin 330, k.val % 2 = 1 →
    (33 ≤ k.val.gcd 330 → k.val % 11 = 0) ∧
    (11 ≤ k.val.gcd 330 → k.val % 11 = 0 ∨ k.val % 15 = 0) := by
  decide +kernel

theorem odd_large_val_eleven {x : V} (ho : x.val % 2 = 1) (h : 33 ≤ x.val.gcd 330) :
    x.val % 11 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).1 h

theorem odd_mid_val_classes {x : V} (ho : x.val % 2 = 1) (h : 11 ≤ x.val.gcd 330) :
    x.val % 11 = 0 ∨ x.val % 15 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).2 h

end Mod330
end

-- MidRoots
section
namespace Mod330

/-- Odd representatives in the zero class modulo `d`. -/
def midOddMultiples (A : Finset V) (d : ℕ) : Finset V :=
  A.filter fun x => x.val % 2 = 1 ∧ x.val % d = 0

/-- Exact counts and occupied zero classes in a normalized middle-root candidate. -/
structure MidRootConstraints (A : Finset V) : Prop where
  odd_card : (A.filter fun x => x.val % 2 = 1).card = 5
  even_card : (A.filter fun x => x.val % 2 = 0).card = 4
  odd_eleven_card : (midOddMultiples A 11).card = 3
  odd_fifteen_card : (midOddMultiples A 15).card = 2
  odd_disjoint : Disjoint (midOddMultiples A 11) (midOddMultiples A 15)
  eleven_class : (A.filter fun x => x.val % 11 = 0) = insert 0 (midOddMultiples A 11)
  fifteen_class : (A.filter fun x => x.val % 15 = 0) = insert 0 (midOddMultiples A 15)
  even_in_classes :
    (A.filter fun x => x.val % 2 = 0 ∧ (x.val % 11 = 0 ∨ x.val % 15 = 0)) = {0}

private theorem insert_zero_subset_class {A : Finset V} (h0 : 0 ∈ A) (d : ℕ) :
    insert 0 (midOddMultiples A d) ⊆ A.filter fun x => x.val % d = 0 := by
  refine Finset.insert_subset (by simp [h0]) ?_
  intro x hx
  obtain ⟨hxA, _, hxd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, hxd⟩

private theorem card_insert_zero_odd (A : Finset V) (d : ℕ) :
    (insert 0 (midOddMultiples A d)).card = (midOddMultiples A d).card + 1 :=
  Finset.card_insert_of_notMem (by simp [midOddMultiples])

private theorem even_in_saturated_class {A : Finset V} {d : ℕ} {x : V}
    (hclass : (A.filter fun z => z.val % d = 0) = insert 0 (midOddMultiples A d))
    (hx : x ∈ A) (he : x.val % 2 = 0) (hd : x.val % d = 0) : x = 0 := by
  have hmem : x ∈ A.filter fun z => z.val % d = 0 := Finset.mem_filter.mpr ⟨hx, hd⟩
  rw [hclass, Finset.mem_insert] at hmem
  rcases hmem with hz | ho
  · exact hz
  · have := (Finset.mem_filter.mp ho).2.1
    omega

/-- Zero uses one place in each class. The other five available places must
cover all five or more odd representatives, forcing equality in both bounds. -/
theorem mid_root_constraints {A : Finset V} (hA : A.card = 9) (h0 : 0 ∈ A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hc : ∀ x ∈ A, x.val % 2 = 1 → x.val % 11 = 0 ∨ x.val % 15 = 0)
    (h11 : (A.filter fun x => x.val % 11 = 0).card ≤ 4)
    (h15 : (A.filter fun x => x.val % 15 = 0).card ≤ 3) : MidRootConstraints A := by
  let odds := A.filter fun x => x.val % 2 = 1
  have hpar (x : V) : (¬ x.val % 2 = 0) ↔ x.val % 2 = 1 := by omega
  have hsum : (A.filter fun x => x.val % 2 = 0).card + odds.card = 9 := by
    simpa only [odds, hpar, hA] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun x => x.val % 2 = 0))
  have hu : midOddMultiples A 11 ∪ midOddMultiples A 15 = odds := by
    ext x
    simp only [midOddMultiples, odds, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, ho, _⟩ | ⟨hx, ho, _⟩) <;> exact ⟨hx, ho⟩
    · rintro ⟨hx, ho⟩
      rcases hc x hx ho with h | h
      · exact Or.inl ⟨hx, ho, h⟩
      · exact Or.inr ⟨hx, ho, h⟩
  have hcount := Finset.card_union_add_card_inter (midOddMultiples A 11) (midOddMultiples A 15)
  rw [hu] at hcount
  have b11 := Finset.card_le_card (insert_zero_subset_class h0 11)
  have b15 := Finset.card_le_card (insert_zero_subset_class h0 15)
  rw [card_insert_zero_odd] at b11 b15
  have n11 : (midOddMultiples A 11).card = 3 := by omega
  have n15 : (midOddMultiples A 15).card = 2 := by omega
  have sat11 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 11)
    (by rw [card_insert_zero_odd, n11]; exact h11)).symm
  have sat15 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 15)
    (by rw [card_insert_zero_odd, n15]; exact h15)).symm
  refine ⟨(show odds.card = 5 by omega), by omega, n11, n15, ?_, sat11, sat15, ?_⟩
  · apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, heven, hd | hd⟩
      · exact even_in_saturated_class sat11 hx heven hd
      · exact even_in_saturated_class sat15 hx heven hd
    · rintro rfl
      simp [h0]


end Mod330
end

-- LargeRoots
section
namespace Mod330

/-- A normalized counterexample has an odd anchor of gcd strictly smaller than 33. -/
theorem normalized_gcd_lt_33 {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) : g < 33 := by
  by_contra! hg
  have hsub : (A.filter fun x => ¬ x.val % 2 = 0) ⊆ A.filter (fun x => x.val % 11 = 0) := by
    intro x hx
    obtain ⟨hx, hodd⟩ := Finset.mem_filter.mp hx
    have ho : x.val % 2 = 1 := by omega
    exact Finset.mem_filter.mpr ⟨hx, odd_large_val_eleven ho (hg.trans (hmin x hx ho))⟩
  have hcard := Finset.card_le_card hsub
  have hcap : (A.filter fun x => x.val % 11 = 0).card ≤ 4 :=
    Pruning.bad_residue_bound hA (11,4) (by decide) 0
  have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
  have hsize := hA.1
  omega

/-- At middle roots all five available odd residue-class slots are occupied. -/
theorem normalized_mid_root {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) (hg : 11 ≤ g) :
    MidRootConstraints A := by
  apply mid_root_constraints hA.1 hA.2.1 heven
  · intro x hx ho
    exact odd_mid_val_classes ho (hg.trans (hmin x hx ho))
  · exact Pruning.bad_residue_bound hA (11,4) (by decide) 0
  · exact Pruning.bad_residue_bound hA (15,3) (by decide) 0

end Mod330
end

-- ExcludeMid
section
namespace Mod330

private theorem difference_mod_zero {d : ℕ} [NeZero d] (hd : d ∣ 330) (x t : V) :
    (x - t).val % d = 0 ↔ x.val % d = t.val % d := by
  let f : V →+* ZMod d := ZMod.castHom hd _
  have value (y : V) : (f y).val = y.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  calc
    (x - t).val % d = 0 ↔ (f x - f t).val = (0 : ZMod d).val := by
      rw [← map_sub, value, ZMod.val_zero]
    _ ↔ f x = f t := (ZMod.val_injective d).eq_iff.trans sub_eq_zero
    _ ↔ x.val % d = t.val % d := by rw [← (ZMod.val_injective d).eq_iff, value, value]

/-- A common lower gcd bound for every even-to-odd pair must be below eleven.
Choose a nonzero even residue. It lies outside the zero class modulo eleven,
so all three odd multiples of eleven share its class modulo fifteen. This would
put four points in a class with capacity three. -/
theorem global_cross_gcd_lt_eleven {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hcross : ∀ t ∈ A, t.val % 2 = 0 → ∀ x ∈ A, x.val % 2 = 1 → g ≤ (x-t).val.gcd 330) :
    g < 11 := by
  by_contra! hg
  have hmin (x : V) (hx : x ∈ A) (ho : x.val % 2 = 1) : g ≤ x.val.gcd 330 := by
    simpa using hcross 0 hA.2.1 (by decide) x hx ho
  have mid := normalized_mid_root hA heven hmin hg
  obtain ⟨t, ht, he, ht0⟩ : ∃ t ∈ A, t.val % 2 = 0 ∧ t ≠ 0 := by
    by_contra! hall
    have hsub : (A.filter fun t => t.val % 2 = 0) ⊆ ({0} : Finset V) := by
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_singleton.mpr (hall t ht he)
    simpa [mid.even_card] using Finset.card_le_card hsub
  have ht11 : t.val % 11 ≠ 0 := by
    intro h
    have hm : t ∈ A.filter fun z => z.val % 2 = 0 ∧ (z.val % 11 = 0 ∨ z.val % 15 = 0) :=
      Finset.mem_filter.mpr ⟨ht, he, Or.inl h⟩
    rw [mid.even_in_classes, Finset.mem_singleton] at hm
    exact ht0 hm
  have tnot : t ∉ midOddMultiples A 11 := by
    intro hm
    have := (Finset.mem_filter.mp hm).2.1
    omega
  have subset : insert t (midOddMultiples A 11) ⊆ A.filter (fun x => x.val % 15 = t.val % 15) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxo
    · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
    obtain ⟨hx, hpar, hx11⟩ := Finset.mem_filter.mp hxo
    have hdpar : (x-t).val % 2 = 1 := by
      have hn : (x-t).val % 2 ≠ 0 := fun h =>
        (by omega : x.val % 2 ≠ t.val % 2) ((difference_mod_zero (d := 2) (by decide) x t).mp h)
      omega
    have hc := odd_mid_val_classes hdpar (hg.trans (hcross t ht he x hx hpar))
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    rcases hc with h11 | h15
    · have heq := (difference_mod_zero (d := 11) (by decide) x t).mp h11
      exact (ht11 (heq.symm.trans hx11)).elim
    · exact (difference_mod_zero (d := 15) (by decide) x t).mp h15
  have lower := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem tnot, mid.odd_eleven_card] at lower
  have upper := Pruning.bad_residue_bound hA (15,3) (by decide) (t.val % 15)
  change (A.filter fun x => x.val % 15 = t.val % 15).card ≤ 3 at upper
  omega

end Mod330
end

-- OneRoot
section
namespace Mod330

/-- The global opposite-parity gcd normalization can always be realized at
three. The projected mod-110 certificate rules out the sole smaller alternative
left by the structural bound. -/
theorem exists_bad_three {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
        (3 : V) ∈ B ∧ CrossGcdMin B 3 := by
  obtain ⟨B,hB,heven,g,hg,hgB,hmin⟩ := exists_normalized_bad_global_min hA
  have small := global_cross_gcd_lt_eleven hB heven hmin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  have cases : g = 3 ∨ g = 5 := by omega
  rcases cases with rfl | rfl
  · exact ⟨B,hB,heven,hgB,hmin⟩
  · exact (exclude_global_five hB heven hgB hmin).elim

theorem registered_of_normalized_three
    (exclude : ∀ B : Finset V, Bad B → (B.filter fun x => x.val % 2 = 0).card ≤ 4 →
      (3 : V) ∈ B → CrossGcdMin B 3 → False) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard hzero hgen hunit
  by_contra hn
  obtain ⟨B,hB,he,h3,hm⟩ := exists_bad_three
    (A := A) ⟨hcard,hzero,hgen,hunit,fun col => hn (collision_violation col)⟩
  exact exclude B hB he h3 hm

end Mod330
end

-- Coverage
section
namespace Mod330

/-- Every proper partial witness extends by its lowest-valued missing residue.
All subsequent missing residues lie strictly above this choice. -/
theorem exists_next_by_val {A W : Finset V} (hin : W ⊆ A) (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x,hxA,hxW,Finset.insert_subset hxA hin,Finset.card_insert_of_notMem hxW,?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h => hyout ((ZMod.val_injective 330 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy,hnot⟩)) hne

/-- The ordered-residue kernel and the cyclic bit masks use this natural representative. -/
theorem raw_sub_val (x w : V) :
    (x.val + 330 - w.val) % 330 = (x-w).val := by
  have bound : w.val ≤ x.val + 330 := by have := w.val_lt; omega
  have h : ((x.val + 330 - w.val : ℕ) : V) = x-w := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((330 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]

theorem raw_gcd_ne_one {x w : V} (h : ¬ IsUnit (x-w)) :
    ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1 := by
  rw [raw_sub_val]
  intro hc
  apply h
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (x-w).val 330).2 hc

theorem eligible_insert_of_bad {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (∀ w ∈ W, ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1) ∧
    ((insert x W).filter fun w => w.val % 2 = 0).card ≤ 4 := by
  refine ⟨fun w hw => raw_gcd_ne_one (hA.2.2.2.1 w (hin hw) x hx),?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.insert_subset hx hin))).trans heven

theorem room_for_even_insert {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (hfresh : x ∉ W) (hxe : x.val % 2 = 0)
    (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (W.filter fun w => w.val % 2 = 0).card < 4 := by
  have bound := (eligible_insert_of_bad hA hin hx heven).2
  have hnot : x ∉ W.filter fun w => w.val % 2 = 0 := fun h => hfresh (Finset.mem_filter.mp h).1
  simp only [Finset.filter_insert, hxe, if_true, Finset.card_insert_of_notMem hnot] at bound
  omega

end Mod330
end

-- MidCRT
section
namespace Mod330.MidCRT
open Finset

private theorem zero_difference {d : ℕ} [NeZero d] (hd : d ∣ 330) (x y : V)
    (h : (x-y).val % d = 0) : x.val % d = y.val % d := by
  let π := ZMod.castHom hd (ZMod d)
  have hv (x : V) : (π x).val = x.val % d := by
    rw [show π x = (x.val : ZMod d) by rw [ZMod.castHom_apply, ZMod.cast_eq_val]]
    exact ZMod.val_natCast _ _
  have he : π (x-y) = 0 := (ZMod.val_eq_zero _).mp (by rwa [hv])
  rw [map_sub, sub_eq_zero] at he
  rw [← hv, ← hv, he]

set_option maxRecDepth 4000 in
private theorem factors : ∀ t : Fin 330, t.val.gcd 330 ≠ 1 →
    t.val % 2 = 0 ∨ t.val % 3 = 0 ∨ t.val % 5 = 0 ∨ t.val % 11 = 0 := by decide

private theorem cross {e o : V} (he : e.val % 2 = 0) (ho : o.val % 2 = 1)
    (h11 : e.val % 11 ≠ o.val % 11) (hu : ¬ IsUnit (o-e)) :
    e.val % 3 = o.val % 3 ∨ e.val % 5 = o.val % 5 := by
  have h := raw_gcd_ne_one hu
  rw [raw_sub_val] at h
  rcases factors ⟨_, (o-e).val_lt⟩ h with h | h | h | h
  · have := zero_difference (by decide : 2 ∣ 330) o e h; omega
  · exact Or.inl (zero_difference (by decide : 3 ∣ 330) o e h).symm
  · exact Or.inr (zero_difference (by decide : 5 ∣ 330) o e h).symm
  · exact False.elim (h11 (zero_difference (by decide : 11 ∣ 330) o e h).symm)

private theorem crt110 {a b : ℕ} (h2 : a % 2 = b % 2) (h5 : a % 5 = b % 5)
    (h11 : a % 11 = b % 11) : a % 110 = b % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 10 11)).1
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)).1 ⟨h2,h5⟩,h11⟩

private theorem crt30 {a b : ℕ} (h2 : a % 2 = b % 2) (h3 : a % 3 = b % 3)
    (h5 : a % 5 = b % 5) : a % 30 = b % 30 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 6 5)).1
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).1 ⟨h2,h3⟩,h5⟩

private theorem three_five {n : ℕ} (h : n % 15 = 0) : n % 3 = 0 ∧ n % 5 = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 15).trans (Nat.dvd_of_mod_eq_zero h)),
   Nat.mod_eq_zero_of_dvd ((by decide : 5 ∣ 15).trans (Nat.dvd_of_mod_eq_zero h))⟩

private theorem common_majority_row {R C : Type*} {a b c e f : R} {u v w x y : C}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (ea : e = a ∨ x = u) (eb : e = b ∨ x = v) (ec : e = c ∨ x = w)
    (fa : f = a ∨ y = u) (fb : f = b ∨ y = v) (fc : f = c ∨ y = w) : e = f := by
  grind only

/-- Capacity at 110 and 30 excludes all pivot-normalized gcd values at least
eleven. Only differences from zero enter the minimum hypothesis. -/
theorem normalized_gcd_lt_eleven {A : Finset V} {g : ℕ} (bad : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) : g < 11 := by
  classical
  by_contra! hg
  have mid := normalized_mid_root bad heven hmin hg
  let O := midOddMultiples A 11
  let E := (A.filter (fun x => x.val % 2 = 0)).erase 0
  have h0 : (0 : V) ∈ A := bad.2.1
  have cardO : O.card = 3 := mid.odd_eleven_card
  have cardE : E.card = 3 := by
    have h0e : (0 : V) ∈ A.filter (fun x => x.val % 2 = 0) := by simp [h0]
    simp [E, card_erase_of_mem h0e, mid.even_card]
  have oinfo {o} (h : o ∈ O) : o ∈ A ∧ o.val % 2 = 1 ∧ o.val % 11 = 0 := mem_filter.mp h
  have einfo {e} (h : e ∈ E) : e ∈ A ∧ e.val % 2 = 0 ∧ e.val % 11 ≠ 0 := by
    obtain ⟨hn, he⟩ := mem_erase.mp h
    obtain ⟨ha, hp⟩ := mem_filter.mp he
    refine ⟨ha, hp, fun hz => hn ?_⟩
    have hb : e ∈ A.filter (fun x => x.val % 2 = 0 ∧ (x.val % 11 = 0 ∨ x.val % 15 = 0)) :=
      mem_filter.mpr ⟨ha, hp, Or.inl hz⟩
    rwa [mid.even_in_classes, mem_singleton] at hb
  have ocols {x y} (hx : x ∈ O) (hy : y ∈ O) (hh : x.val % 5 = y.val % 5) : x = y := by
    obtain ⟨hxA,hx2,hx11⟩ := oinfo hx
    obtain ⟨hyA,hy2,hy11⟩ := oinfo hy
    have he := crt110 (hx2.trans hy2.symm) hh (hx11.trans hy11.symm)
    exact card_le_one_iff.mp (Pruning.bad_residue_bound bad (110,1) (by decide) (y.val % 110))
      (mem_filter.mpr ⟨hxA, he⟩) (mem_filter.mpr ⟨hyA, rfl⟩)
  have eo {e o} (he : e ∈ E) (ho : o ∈ O) :
      e.val % 3 = o.val % 3 ∨ e.val % 5 = o.val % 5 := by
    obtain ⟨heA, he2, he11⟩ := einfo he
    obtain ⟨hoA, ho2, ho11⟩ := oinfo ho
    exact cross he2 ho2 (by rwa [ho11]) (bad.2.2.2.1 e heA o hoA)
  obtain ⟨a, b, c, hab, hac, hbc, three⟩ := card_eq_three.mp cardO
  have ha : a ∈ O := by simp [three]
  have hb : b ∈ O := by simp [three]
  have hc : c ∈ O := by simp [three]
  have ab := fun h => hab (ocols ha hb h)
  have ac := fun h => hac (ocols ha hc h)
  have bc := fun h => hbc (ocols hb hc h)
  have row {e f} (he : e ∈ E) (hf : f ∈ E) : e.val % 3 = f.val % 3 := by
    exact common_majority_row ab ac bc (eo he ha) (eo he hb) (eo he hc)
      (eo hf ha) (eo hf hb) (eo hf hc)
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < E.card by omega)
  have vary : ∃ f ∈ E, f.val % 5 ≠ e.val % 5 := by
    by_contra! hall
    have sub : E ⊆ A.filter (fun f => f.val % 30 = e.val % 30) := by
      intro f hf
      exact mem_filter.mpr ⟨(einfo hf).1, crt30 ((einfo hf).2.1.trans (einfo he).2.1.symm)
        (row hf he) (hall f hf)⟩
    have hle := (card_le_card sub).trans (Pruning.bad_residue_bound bad (30,2) (by decide) _)
    omega
  obtain ⟨f, hf, hef⟩ := vary
  have orow {o} (ho : o ∈ O) : o.val % 3 = e.val % 3 := by
    rcases eo he ho with hr | hc
    · exact hr.symm
    rcases eo hf ho with hr' | hc'
    · exact hr'.symm.trans (row hf he)
    · exact False.elim (hef (hc'.trans hc.symm))
  let B := midOddMultiples A 15
  obtain ⟨p, q, hpq, two⟩ := card_eq_two.mp (show B.card = 2 from mid.odd_fifteen_card)
  have hp : p ∈ B := by simp [two]
  have hq : q ∈ B := by simp [two]
  have binfo {b} (hb : b ∈ B) : b ∈ A ∧ b.val % 2 = 1 ∧ b.val % 15 = 0 := mem_filter.mp hb
  have different : p.val % 11 ≠ q.val % 11 := by
    intro h
    have pp := (binfo hp).2
    have qq := (binfo hq).2
    have he : p.val % 30 = q.val % 30 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 15)).1
        ⟨pp.1.trans qq.1.symm, pp.2.trans qq.2.symm⟩
    have h330 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 11)).1 ⟨he,h⟩
    change p.val % 330 = q.val % 330 at h330
    rw [Nat.mod_eq_of_lt p.val_lt, Nat.mod_eq_of_lt q.val_lt] at h330
    exact hpq (ZMod.val_injective 330 h330)
  have rowcol {u} (hu : u ∈ E) : u.val % 3 = 0 ∨ u.val % 5 = 0 := by
    obtain ⟨v,hv,hd⟩ : ∃ v ∈ B, u.val % 11 ≠ v.val % 11 := by
      by_cases h : u.val % 11 = p.val % 11
      · exact ⟨q, hq, h ▸ different⟩
      · exact ⟨p, hp, h⟩
    obtain ⟨huA,hu2,_⟩ := einfo hu
    obtain ⟨hvA,hv2,hv15⟩ := binfo hv
    exact (cross hu2 hv2 hd (bad.2.2.2.1 u huA v hvA)).imp
      (fun h => h.trans (three_five hv15).1) (fun h => h.trans (three_five hv15).2)
  have erow : e.val % 3 = 0 := by
    rcases rowcol he with h | h
    · exact h
    rcases rowcol hf with h' | h'
    · exact (row he hf).trans h'
    · exact False.elim (hef (h'.trans h.symm))
  have allZero (u : V) (hu : u ∈ A) : u.val % 3 = 0 := by
    by_cases hp : u.val % 2 = 0
    · by_cases hz : u = 0
      · simp [hz]
      · exact (row (mem_erase.mpr ⟨hz, mem_filter.mpr ⟨hu,hp⟩⟩ : u ∈ E) he).trans erow
    · have ho : u.val % 2 = 1 := by omega
      rcases odd_mid_val_classes ho (hg.trans (hmin u hu ho)) with h | h
      · exact (orow (mem_filter.mpr ⟨hu,ho,h⟩ : u ∈ O)).trans erow
      · exact (three_five h).1
  have hfull : A.filter (fun u => u.val % 3 = 0) = A := filter_true_of_mem allZero
  exact bad.2.2.2.2 (violation_collision (Mod330Capacity.prefix_overflow_330 A A 3 0 6
    bad.1 (fun _ hx => hx) (by decide) (by decide) (by rw [hfull, bad.1]; decide) (by decide)))

end Mod330.MidCRT
end

-- Frontier
section
namespace Mod330

/-- A successful row means that every extension is ruled out. The empty
remaining depth is a complete counterexample and must therefore fail. -/
def exhausted {σ : Type*} (choices : σ → List ℕ) (advance : σ → ℕ → Option σ) :
    ℕ → σ → Bool
  | 0, _ => false
  | n+1, s =>
      (choices s).all fun x =>
        match advance s x with
        | none => true
        | some s' => exhausted choices advance n s'

/-- Soundness for any implementation with a complete one-step extension.
The relation W can carry the fixed bad set and its unenumerated points. -/
theorem exhausted_sound {σ : Type*} (choices : σ → List ℕ)
    (advance : σ → ℕ → Option σ) (W : ℕ → σ → Prop)
    (extend : ∀ n s, W (n+1) s →
      ∃ x ∈ choices s, ∃ s', advance s x = some s' ∧ W n s') :
    ∀ n s, exhausted choices advance n s = true → ¬ W n s := by
  intro n
  induction n with
  | zero => intro s h; simp [exhausted] at h
  | succ n ih =>
    intro s h hw
    obtain ⟨x, hx, s', hstep, hrem⟩ := extend n s hw
    have hit := List.all_eq_true.mp h x hx
    simp only [hstep] at hit
    exact ih s' hit hrem

/-- Collisions in a partial set persist under every extension. -/
theorem Collision.mono {S T : Finset V} (hst : S ⊆ T) (c : Collision S) :
    Collision T := by
  obtain ⟨a, ha, s, hs, t, ht, hst', he⟩ := c
  exact ⟨a, hst ha, s, hs.trans (Finset.erase_subset_erase a hst),
    t, ht.trans (Finset.erase_subset_erase a hst), hst', he⟩

end Mod330
end

-- Engine
section
namespace Mod330.Engine

abbrev Row := ℕ × ℕ

structure Node where
  rows : List Row
  pool : List ℕ
  deriving Repr

def diff (x a : ℕ) : ℕ := (x + 330 - a) % 330

def rotate (s d : ℕ) : ℕ :=
  ((s <<< d) &&& (2^330-1)) ||| (s >>> (330-d))

def push (s d : ℕ) : Option ℕ :=
  let t := rotate s d
  if s &&& t = 0 then some (s ||| t) else none

def oldRow (b : ℕ) (r : Row) : Option Row :=
  (push r.2 (diff b r.1)).map (fun q => (r.1, q))

/-- The support of the newly introduced anchor, grown from the empty sum. -/
def newRow (b : ℕ) (rows : List Row) : Option ℕ :=
  rows.foldlM (fun s r => push s (diff r.1 b)) 1

def compatible (x y : ℕ) : Bool := Nat.gcd (diff x y) 330 != 1

def choices (s : Node) : List ℕ :=
  if 9 ≤ s.rows.length + s.pool.length then s.pool else []

def advance (s : Node) (b : ℕ) : Option Node := do
  let rest ← s.rows.mapM (oldRow b)
  let m ← newRow b s.rows
  let rows := (b,m) :: rest
  let pool := s.pool.filter (fun y => b < y && compatible b y)
  return ⟨rows, pool⟩

def initial (g : ℕ) : Node :=
  ⟨[(0, 1 ||| (1 <<< g)), (g, 1 ||| (1 <<< (330-g)))],
    (List.range 330).filter fun y =>
      y != 0 && y != g && compatible y 0 && compatible y g⟩

def certificate (g : ℕ) : Bool :=
  Mod330.exhausted choices advance 7 (initial g)

end Mod330.Engine
end

-- BitSupport
section
namespace Mod330.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 330) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 330) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 330 - d.val + z.val < 330 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centeredSum a (insert x S) = (x-a) + centeredSum a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

theorem tracks_empty (a : V) : Tracks (1#330) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 330} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

private theorem and_eq_zero_iff (m n : BitVec 330) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 330 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 330} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centeredSum a S = centeredSum a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centeredSum a P = centeredSum a (insert x Q)) : False := by
      apply hdis (centeredSum a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^330 - 1)) ||| (s >>> (330-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^330 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 330) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 330) (d : ℕ) (hd : d < 330) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#330) a ∅).mpr (tracks_empty a)

theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Mod330.Bits
end

-- RowSound
section
namespace Mod330.RowSound

open Finset Engine Bits

def anchor (r : Row) : V := (r.1 : V)
def anchors (rs : List Row) : List V := rs.map anchor
def points (rs : List Row) : Finset V := (anchors rs).toFinset

def rowOK (X : Finset V) (r : Row) : Prop :=
  r.1 < 330 ∧ TracksNat r.2 (anchor r) (X.erase (anchor r))

private theorem push_ok {A X : Finset V} {a b : V} {s : ℕ} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hs : TracksNat s a X) (hb : b ∉ X) :
    push s (diff b.val a.val) = some (extendMask s (b-a).val) ∧
      TracksNat (extendMask s (b-a).val) a (insert b X) := by
  refine ⟨?_, tracksNat_insert hs hb⟩
  have h := no_overlap_of_no_collision hn ha hX hs hb
  rw [show diff b.val a.val = (b-a).val from raw_sub_val b a]
  simp only [push, show Engine.rotate = Bits.rot from rfl, h, if_true, extendMask]

theorem oldRow_ok {A X : Finset V} {b : V} {r : Row}
    (hn : ¬ Collision A) (hX : X ⊆ A) (hbA : b ∈ A) (hb : b ∉ X)
    (hrX : anchor r ∈ X) (hr : rowOK X r) :
    ∃ t, oldRow b.val r = some t ∧ t.1 = r.1 ∧ rowOK (insert b X) t := by
  have hne : anchor r ≠ b := fun e => hb (e ▸ hrX)
  have hin : insert b (X.erase (anchor r)) ⊆ A.erase (anchor r) := by
    exact insert_subset (mem_erase.mpr ⟨hne.symm, hbA⟩) (erase_subset_erase _ hX)
  have hu := push_ok hn (hX hrX) hin hr.2 (fun h => hb (mem_erase.mp h).2)
  have hval : (anchor r).val = r.1 := ZMod.val_natCast_of_lt hr.1
  refine ⟨(r.1, extendMask r.2 (b-anchor r).val), ?_, rfl, hr.1, ?_⟩
  · simp only [oldRow, ← hval, hu.1, Option.map_some]
  · change TracksNat _ (anchor r) ((insert b X).erase (anchor r))
    simpa only [erase_insert_of_ne hne.symm] using hu.2

theorem oldRows_ok {A X : Finset V} (rs : List Row) {b : V}
    (hn : ¬ Collision A) (hX : X ⊆ A) (hbA : b ∈ A) (hb : b ∉ X)
    (hr : ∀ r ∈ rs, anchor r ∈ X ∧ rowOK X r) :
    ∃ ts, rs.mapM (oldRow b.val) = some ts ∧ anchors ts = anchors rs ∧
      ∀ t ∈ ts, rowOK (insert b X) t := by
  induction rs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons r rs ih =>
    have hh := hr r (by simp)
    obtain ⟨t, ht, he, hOK⟩ := oldRow_ok hn hX hbA hb hh.1 hh.2
    obtain ⟨ts, hts, hes, hOKs⟩ := ih (fun p hp => hr p (by simp [hp]))
    refine ⟨t :: ts, by simp [List.mapM_cons, ht, hts], ?_, ?_⟩
    · simpa only [anchors, List.map_cons] using congrArg₂ List.cons
        (show anchor t = anchor r by simp only [anchor, he]) hes
    · simpa only [List.forall_mem_cons] using And.intro hOK hOKs

private theorem fold_ok {A : Finset V} {b : V} (hn : ¬ Collision A) (hb : b ∈ A)
    (rs : List Row) {X : Finset V} {s : ℕ} (hs : TracksNat s b X) (hX : X ⊆ A.erase b)
    (hnodup : (anchors rs).Nodup)
    (hr : ∀ r ∈ rs, r.1 < 330 ∧ anchor r ∈ A.erase b ∧ anchor r ∉ X) :
    ∃ m, rs.foldlM (fun n r => push n (diff r.1 b.val)) s = some m ∧
      TracksNat m b (X ∪ points rs) := by
  induction rs generalizing X s with
  | nil => exact ⟨s, rfl, by simpa [points, anchors] using hs⟩
  | cons r rs ih =>
    have hh := hr r (by simp)
    have hd : anchor r ∉ anchors rs ∧ (anchors rs).Nodup := List.nodup_cons.mp hnodup
    have hin := insert_subset hh.2.1 hX
    have hu := push_ok hn hb hin hs hh.2.2
    have hval : (anchor r).val = r.1 := ZMod.val_natCast_of_lt hh.1
    rw [hval] at hu
    obtain ⟨m, hfold, hm⟩ := ih hu.2 hin hd.2 (by
      intro t ht
      have ht' := hr t (by simp [ht])
      refine ⟨ht'.1, ht'.2.1, ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨fun e => hd.1 (e ▸ List.mem_map.mpr ⟨t, ht, rfl⟩), ht'.2.2⟩)
    refine ⟨m, by rw [List.foldlM_cons, hu.1]; exact hfold, ?_⟩
    have hunion : X ∪ points (r :: rs) = insert (anchor r) X ∪ points rs := by
      ext z
      simp [points, anchors, or_left_comm]
    rwa [hunion]

theorem newRow_ok {A : Finset V} {b : V} (rs : List Row) (hn : ¬ Collision A)
    (hb : b ∈ A) (hnodup : (anchors rs).Nodup)
    (hr : ∀ r ∈ rs, r.1 < 330 ∧ anchor r ∈ A.erase b) :
    ∃ m, newRow b.val rs = some m ∧ TracksNat m b (points rs) := by
  simpa only [newRow, empty_union] using fold_ok hn hb rs (tracksNat_empty b)
    (empty_subset _) hnodup (fun r h => ⟨(hr r h).1, (hr r h).2, notMem_empty _⟩)

theorem advance_ok {A : Finset V} {b : V} (n : Node) (hn : ¬ Collision A)
    (hb : b ∈ A) (hfresh : b ∉ points n.rows) (hsub : points n.rows ⊆ A)
    (hnodup : (anchors n.rows).Nodup) (hrows : ∀ r ∈ n.rows, rowOK (points n.rows) r) :
    ∃ n', advance n b.val = some n' ∧ anchors n'.rows = b :: anchors n.rows ∧
      (∀ r ∈ n'.rows, rowOK (insert b (points n.rows)) r) ∧
      n'.pool = n.pool.filter (fun y => b.val < y && compatible b.val y) := by
  have mem (r : Row) (hr : r ∈ n.rows) : anchor r ∈ points n.rows := by
    simpa only [points, List.mem_toFinset, anchors, List.mem_map] using
      (show ∃ t ∈ n.rows, anchor t = anchor r from ⟨r, hr, rfl⟩)
  obtain ⟨ts, hts, hanc, hok⟩ := oldRows_ok n.rows hn hsub hb hfresh
    (fun r hr => ⟨mem r hr, hrows r hr⟩)
  obtain ⟨m, hm, hsup⟩ := newRow_ok n.rows hn hb hnodup (by
    intro r hr
    exact ⟨(hrows r hr).1, mem_erase.mpr ⟨fun e => hfresh (e ▸ mem r hr), hsub (mem r hr)⟩⟩)
  refine ⟨⟨(b.val, m) :: ts, _⟩, ?_, ?_, ?_, rfl⟩
  · simp only [advance, hts, hm]; rfl
  · change anchor (b.val, m) :: anchors ts = _
    rw [hanc]; simp [anchor]
  · refine List.forall_mem_cons.mpr ⟨?_, hok⟩
    refine ⟨b.val_lt, ?_⟩
    simpa only [anchor, ZMod.natCast_zmod_val, erase_insert hfresh] using hsup


end Mod330.RowSound
end

-- Global
section
namespace Mod330.Search

open Engine RowSound Finset

/-- The pool can contain extra vertices. Every point of the fixed nine-point
counterexample not yet selected must still be present. -/
structure Live (A : Finset V) (depth : ℕ) (s : Node) : Prop where
  sub : points s.rows ⊆ A
  pool : ∀ x ∈ A, x ∉ points s.rows → x.val ∈ s.pool
  distinct : (anchors s.rows).Nodup
  masks : ∀ r ∈ s.rows, rowOK (points s.rows) r
  size : (points s.rows).card + depth = 9

private theorem enough {A : Finset V} (hA : A.card = 9) {depth : ℕ} {s : Node}
    (hw : Live A depth s) : 9 ≤ s.rows.length + s.pool.length := by
  let missing := (A \ points s.rows).image ZMod.val
  have hsub : missing ⊆ s.pool.toFinset := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact List.mem_toFinset.mpr (hw.pool x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  have hs : missing.card = A.card - (points s.rows).card := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective 330),
      Finset.card_sdiff_of_subset hw.sub]
  have hp := (card_le_card hsub).trans s.pool.toFinset_card_le
  have hr : (points s.rows).card ≤ s.rows.length := by
    simpa [points, anchors] using (anchors s.rows).toFinset_card_le
  omega

/-- Every abstract bad set extends through one genuine, ordered search edge.
Only the public soundness condition for an optional additional guard is needed. -/
theorem extend {A : Finset V} (bad : Bad A)
    (guard : Node → ℕ → Bool)
    (safe : ∀ n s, Live A (n+1) s → ∀ x ∈ A, x ∉ points s.rows → guard s x.val = true)
    (n : ℕ) (s : Node) (hw : Live A (n+1) s) :
    ∃ x ∈ (choices s).filter (guard s), ∃ s', advance s x = some s' ∧ Live A n s' := by
  obtain ⟨x,hx,fresh,hin,hcard,hmin⟩ := exists_next_by_val hw.sub (by
    have := hw.size
    have := bad.1
    omega)
  obtain ⟨s',hnext,ha,hm,hpool⟩ := advance_ok s bad.2.2.2.2 hx fresh hw.sub hw.distinct hw.masks
  have hpts : points s'.rows = insert x (points s.rows) := by
    simp only [points, ha, List.toFinset_cons]
  have hchoices : x.val ∈ choices s := by
    simpa only [choices, if_pos (enough bad.1 hw)] using hw.pool x hx fresh
  refine ⟨x.val, List.mem_filter.mpr ⟨hchoices,safe n s hw x hx fresh⟩,s', hnext, ?_⟩
  refine ⟨hpts ▸ hin, ?_, ?_, ?_, ?_⟩
  · intro y hy hyout
    rw [hpts] at hyout
    have hprior := hw.pool y hy (fun h => hyout (mem_insert_of_mem h))
    have hc := raw_gcd_ne_one (bad.2.2.2.1 y hy x hx)
    rw [hpool, List.mem_filter]
    exact ⟨hprior, by simpa [compatible, diff] using And.intro (hmin y hy hyout) hc⟩
  · rw [ha, List.nodup_cons]
    exact ⟨fun h => fresh (List.mem_toFinset.mpr h), hw.distinct⟩
  · simpa only [hpts] using hm
  · rw [hpts,hcard]
    have := hw.size
    omega

end Mod330.Search
end

-- InitialSound
section
namespace Mod330.InitialSound

open Finset Engine Bits RowSound


theorem rot_one (d : ℕ) (hd : d < 330) : rot 1 d = 1 <<< d := by
  have hsmall : (1 <<< d : ℕ) < 2^330 := by
    simpa only [Nat.shiftLeft_eq, one_mul] using Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have hr : (1 : ℕ) >>> (330 - d) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (one_lt_pow' (by decide : 1 < (2 : ℕ)) (by omega))
  simp only [rot, Nat.and_two_pow_sub_one_of_lt_two_pow hsmall, hr, Nat.or_zero]

theorem singleton_tracks (a x : V) :
    TracksNat (1 ||| (1 <<< (x-a).val)) a {x} := by
  simpa only [extendMask, rot_one _ (x-a).val_lt, insert_empty_eq] using
    tracksNat_insert (x := x) (tracksNat_empty a) (notMem_empty _)

theorem initial_anchors (g : ℕ) : anchors (initial g).rows = [0, (g : V)] := by
  simp [initial, anchors, anchor]

theorem initial_points (g : ℕ) : points (initial g).rows = {0, (g : V)} := by
  simp [points, initial_anchors]

theorem initial_rows_ok {g : ℕ} (hgpos : 0 < g) (hglt : g < 330) :
    ∀ r ∈ (initial g).rows, rowOK (points (initial g).rows) r := by
  have hgval : (g : V).val = g := ZMod.val_natCast_of_lt hglt
  have hgz : (g : V) ≠ 0 := by
    intro e
    rw [e, ZMod.val_zero] at hgval
    omega
  let _ : NeZero (g : V) := ⟨hgz⟩
  have hgneg : (0 - (g : V)).val = 330-g := by
    rw [zero_sub, ZMod.val_neg_of_ne_zero, hgval]
  intro r hr
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨show 0 < 330 by decide, ?_⟩
    simpa [initial_points, anchor, Ne.symm hgz, hgval] using singleton_tracks 0 (g : V)
  · refine ⟨hglt, ?_⟩
    have hs := singleton_tracks (g : V) 0
    rw [hgneg] at hs
    have he : ({0, (g : V)} : Finset V).erase (g : V) = {0} := by
      rw [erase_insert_of_ne (Ne.symm hgz)]
      simp
    simpa only [initial_points, anchor, he] using hs

theorem initial_pool {A : Finset V} {g : ℕ} (hA : Bad A)
    (hglt : g < 330) (hg : (g : V) ∈ A) {x : V}
    (hx : x ∈ A) (hmiss : x ∉ points (initial g).rows) : x.val ∈ (initial g).pool := by
  have hgval : (g : V).val = g := ZMod.val_natCast_of_lt hglt
  have hx0 : x ≠ 0 := fun e => hmiss (by simp [initial_points, e])
  have hxg : x ≠ (g : V) := fun e => hmiss (by simp [initial_points, e])
  have hv0 : x.val ≠ 0 := fun e => hx0 (ZMod.val_injective 330 (by simpa using e))
  have hvg : x.val ≠ g := fun e => hxg (ZMod.val_injective 330 (e.trans hgval.symm))
  have h0 := raw_gcd_ne_one (hA.2.2.2.1 0 hA.2.1 x hx)
  have h1 := raw_gcd_ne_one (hA.2.2.2.1 (g : V) hg x hx)
  simp only [ZMod.val_zero] at h0
  have h0' : x.val.gcd 330 ≠ 1 := by simpa [Nat.mod_eq_of_lt x.val_lt] using h0
  rw [hgval] at h1
  simp [initial, x.val_lt, hv0, hvg, compatible, diff, h0', h1]

/-- All starting invariants for the seven normalized edge types. -/
theorem initial_ok {A : Finset V} {g : ℕ} (hA : Bad A)
    (h7 : g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ)) (hg : (g : V) ∈ A) :
    points (initial g).rows = {0, (g : V)} ∧ (points (initial g).rows).card = 2 ∧
      points (initial g).rows ⊆ A ∧ (anchors (initial g).rows).Nodup ∧
      (∀ r ∈ (initial g).rows, rowOK (points (initial g).rows) r) ∧
      ∀ x ∈ A, x ∉ points (initial g).rows → x.val ∈ (initial g).pool := by
  have bounds : 0 < g ∧ g < 330 := by
    simp only [mem_insert, mem_singleton] at h7
    omega
  have hgz : (g : V) ≠ 0 := by
    intro e
    have hv := ZMod.val_natCast_of_lt bounds.2
    rw [e, ZMod.val_zero] at hv
    omega
  refine ⟨initial_points _, ?_, ?_, ?_, initial_rows_ok bounds.1 bounds.2,
    fun _ hx hmiss => initial_pool hA bounds.2 hg hx hmiss⟩
  · simp [initial_points, Ne.symm hgz]
  · rw [initial_points]
    exact insert_subset hA.2.1 (singleton_subset_iff.mpr hg)
  · simp [initial_anchors, Ne.symm hgz]


end Mod330.InitialSound
end

-- Endpoint
section
namespace Mod330.Search

open Engine RowSound Finset

def prunedChoices (g : ℕ) (s : Node) : List ℕ :=
  (choices s).filter (Pruning.eligible g s.rows)

def rootCheck (g : ℕ) : Bool :=
  exhausted (prunedChoices g) advance 7 (initial g)

/-- The only assumptions in this transfer are the seven explicit finite
computations. No decidability assumption on the conjecture is needed. -/
theorem from_roots (checked : ∀ g ∈ ({3,5,11,15,33,55,165} : Finset ℕ),
      rootCheck g = true) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard hzero hgen hunit
  by_contra hcap
  have bad : Bad A := ⟨hcard,hzero,hgen,hunit,fun h => hcap (collision_violation h)⟩
  obtain ⟨B,hB,heven,g,hg,hgB,hmin⟩ := exists_normalized_bad_min bad
  obtain ⟨_,hsize,hsub,hn,hr,hpool⟩ := InitialSound.initial_ok hB hg hgB
  have live : Live B 7 (initial g) := ⟨hsub,hpool,hn,hr,by omega⟩
  apply exhausted_sound (prunedChoices g) advance (Live B) _ 7 (initial g) (checked g hg) live
  intro n s
  apply extend hB (fun t => Pruning.eligible g t.rows)
  intro m t hw x hx hf
  exact Pruning.eligible_of_bad hB heven hmin hw.distinct
    (fun r hm => (hw.masks r hm).1) hw.sub hx hf


end Mod330.Search
end

-- PivotRoots
section
namespace Mod330.MidCRT

open Search

/-- The pivot-normalized modulus-330 problem needs valid search results only for 3 and 5. -/
theorem from_two_pivot_roots (checked : ∀ g ∈ ({3,5} : Finset ℕ), rootCheck g = true) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard hzero hgen hunit
  by_contra hcap
  have bad : Bad A := ⟨hcard,hzero,hgen,hunit,fun h => hcap (collision_violation h)⟩
  obtain ⟨B,hB,heven,g,hg,hgB,hmin⟩ := exists_normalized_bad_min bad
  have hg' : g ∈ ({3,5} : Finset ℕ) := by
    have := normalized_gcd_lt_eleven hB heven hmin
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    omega
  obtain ⟨_,hsize,hsub,hn,hr,hpool⟩ := InitialSound.initial_ok hB hg hgB
  have live : Live B 7 (Engine.initial g) := ⟨hsub,hpool,hn,hr,by omega⟩
  apply exhausted_sound (prunedChoices g) Engine.advance (Live B) _ 7 (Engine.initial g) (checked g hg') live
  intro n s
  apply extend hB (fun t => Pruning.eligible g t.rows)
  intro m t hw x hx hf
  exact Pruning.eligible_of_bad hB heven hmin hw.distinct
    (fun r hm => (hw.masks r hm).1) hw.sub hx hf

end Mod330.MidCRT
end

-- TerminalCliques
section
namespace Mod330.TerminalCliques

structure Example where
  core : List ℕ
  extra : List ℕ
  center : V
  left : Finset V
  right : Finset V

def points (core extra : List ℕ) : Finset V :=
  ((core ++ extra).map (fun n => (n : V))).toFinset

def examples : List Example := [
  ⟨[0, 3, 5, 11, 95], [15, 141, 153, 165], 0, {15, 141}, {3, 153}⟩,
  ⟨[0, 3, 5, 55, 143], [51, 309, 315, 319], 0, {5, 55, 309}, {3, 51, 315}⟩,
  ⟨[0, 3, 11, 25, 55], [15, 105, 213, 215], 0, {3}, {15, 105, 213}⟩,
  ⟨[0, 3, 11, 25, 205], [93, 165, 225, 275], 0, {3, 93, 165}, {11, 25, 225}⟩,
  ⟨[0, 3, 25, 55, 185], [45, 159, 209, 219], 0, {3, 25, 55}, {45, 159, 209}⟩,
  ⟨[0, 3, 25, 65, 145], [159, 209, 215, 321], 0, {159}, {65, 209, 215}⟩,
  ⟨[0, 3, 25, 65, 145], [209, 215, 279, 321], 0, {65, 145, 209, 215}, {25, 279}⟩,
  ⟨[0, 3, 35, 175, 245], [159, 319, 321, 325], 0, {159, 175, 321}, {325}⟩,
  ⟨[0, 3, 35, 175, 245], [279, 319, 321, 325], 0, {3, 279, 319}, {35, 245, 321}⟩,
  ⟨[0, 3, 35, 215, 265], [141, 225, 249, 319], 0, {3, 141}, {225, 249}⟩,
  ⟨[0, 3, 95, 175, 185], [9, 129, 319, 325], 0, {9, 319}, {3, 325}⟩,
  ⟨[0, 3, 115, 121, 205], [15, 141, 153, 165], 0, {15, 141}, {3, 153}⟩,
  ⟨[0, 3, 121, 245, 275], [15, 105, 213, 325], 0, {3}, {15, 105, 213}⟩,
  ⟨[0, 3, 125, 253, 325], [21, 153, 165, 321], 0, {3, 153, 165}, {321}⟩,
  ⟨[0, 3, 143, 215, 235], [21, 153, 165, 321], 0, {3, 153, 165}, {321}⟩,
  ⟨[0, 3, 245, 275, 295], [45, 159, 219, 319], 0, {3, 45}, {159, 219}⟩
]

def Example.Valid (e : Example) : Prop :=
  let P := points e.core e.extra
  P.card = 9 ∧ e.center ∈ P ∧ e.left ⊆ P.erase e.center ∧
  e.right ⊆ P.erase e.center ∧ e.left ≠ e.right ∧
  centeredSum e.center e.left = centeredSum e.center e.right

instance (e : Example) : Decidable e.Valid := by unfold Example.Valid; infer_instance

theorem verified_examples : examples.all (fun e => decide e.Valid) = true := by decide +kernel

def pairs : List (List ℕ × List ℕ) := examples.map (fun e => (e.core,e.extra))

/-- Any extension of a listed configuration has an explicit collision. The
enumeration of which configurations reach this terminal list is separate. -/
theorem collision_of_listed {core extra : List ℕ} {A : Finset V}
    (hm : (core,extra) ∈ pairs) (hA : points core extra ⊆ A) : Collision A := by
  obtain ⟨e, he, hp⟩ := List.mem_map.mp hm
  have core_eq : e.core = core := congrArg Prod.fst hp
  have extra_eq : e.extra = extra := congrArg Prod.snd hp
  subst core extra
  obtain ⟨_,ha,hl,hr,hn,hv⟩ := of_decide_eq_true (List.all_eq_true.mp verified_examples e he)
  have hs := Finset.erase_subset_erase e.center hA
  exact ⟨e.center,hA ha,e.left,hl.trans hs,e.right,hr.trans hs,hn,hv⟩

end Mod330.TerminalCliques
end

-- ReleaseEntry
section

end

#print axioms Mod330.projected_axis_profile
#print axioms Mod330.exclude_global_five
#print axioms Mod330.MidCRT.normalized_gcd_lt_eleven
#print axioms Mod330.MidCRT.from_two_pivot_roots
#print axioms Mod330.exists_bad_three
#print axioms Mod330.registered_of_normalized_three
#print axioms Mod330.TerminalCliques.collision_of_listed
