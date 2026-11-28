import OMAStatements.S_oeis_a398259

/-!
The next zero after the 26 reported by OEIS occurs at 700000442. The prefix
fixes the last indices for all nine-digit decimal digit sums. An induction
preserves that table across the long middle interval. A finite trace checks
every remaining candidate through the index whose predecessor has digit sum 78.
-/

namespace A398259Cert

open OMA.S_oeis_a398259

def tab (d : ℕ) : ℕ :=
  (#[541, 577, 528, 593, 583, 609, 591, 578, 603, 594, 589, 575,
     590, 597, 606, 605, 600, 608, 602, 611, 362, 276, 612, 633,
     634, 620, 266, 619, 592, 623, 622, 596, 467, 414, 629, 268,
     646, 152, 617, 631, 599, 645, 621, 649, 571, 308, 637, 651,
     643, 640, 506, 630, 647, 657, 658, 653, 182, 664, 439, 435,
     323, 161, 404, 642, 659, 671, 441, 673, 663, 676, 660, 677,
     667, 668, 678, 681, 674, 675, 0, 669, 656, 688] : Array ℕ).getD d 0

set_option maxRecDepth 6000 in
theorem tab_pos {d : ℕ} (hd : d < 78) : 0 < tab d :=
  (show ∀ i : Fin 78, 0 < tab i.val by decide +kernel) ⟨d, hd⟩

set_option maxRecDepth 6000 in
theorem tab_le {d : ℕ} (hd : d ≤ 81) : tab d ≤ 688 :=
  (show ∀ i : Fin 82, tab i.val ≤ 688 by decide +kernel) ⟨d, by omega⟩

theorem tab_missing : tab 78 = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_cert :
    (∀ d : Fin 82, (state 1001).last.getD d.val 0 = tab d.val) ∧
      81 < a 1001 ∧ a 1001 < 1001 := by decide +kernel

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

private def checkZeroWindow : ℕ → ℕ → RecState → Bool
  | 0, _, _ => true
  | k + 1, i, s =>
      decide (s.value = 0 ↔ i ∈ zeroPositions) &&
        checkZeroWindow k (i + 1) (advance i s)

private theorem checkZeroWindow_correct (k i n : ℕ)
    (hc : checkZeroWindow k i (state i) = true) (hlo : i ≤ n) (hhi : n < i + k) :
    a n = 0 ↔ n ∈ zeroPositions := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    change (decide ((state i).value = 0 ↔ i ∈ zeroPositions) &&
      checkZeroWindow k (i + 1) (state (i + 1))) = true at hc
    obtain ⟨thisStep, nextSteps⟩ := Bool.and_eq_true_iff.mp hc
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact of_decide_eq_true thisStep
    · exact ih (i + 1) nextSteps (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkFirst1001 : checkZeroWindow 1001 1 (state 1) = true := by
  decide +kernel

theorem prefix_zeros {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 1001) :
    a n = 0 ↔ n ∈ zeroPositions :=
  checkZeroWindow_correct 1001 1 n checkFirst1001 lo (by omega)

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

private lemma digitSum_step (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.sum_cons]

private lemma digits_below (k x : ℕ) (hx : x < 7 * 10 ^ k) :
    digitSum x ≤ 6 + 9 * k ∧ (digitSum x = 6 + 9 * k → x + 1 = 7 * 10 ^ k) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hx ⊢
    have hdiv : x / 10 = 0 := by omega
    have hmod : x % 10 = x := Nat.mod_eq_of_lt (by omega)
    have hs := digitSum_step x
    have hz : digitSum 0 = 0 := by simp [digitSum]
    rw [hdiv, hmod, hz, Nat.add_zero] at hs
    omega
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hx ⊢
    have hq : x / 10 < 7 * 10 ^ k := by omega
    obtain ⟨hb, he⟩ := ih (x / 10) hq
    rw [digitSum_step x]
    constructor
    · omega
    · intro h
      have hg : digitSum (x / 10) = 6 + 9 * k := by omega
      have := he hg
      omega

lemma small_sum {x : ℕ} (hx : x < 699999999) : digitSum x < 78 := by
  have h := digits_below 8 x (by norm_num; omega)
  norm_num at h
  omega

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

/-- As long as the current term is large, updating its last occurrence leaves
the last occurrences of all possible (nine-digit) decimal digit sums fixed. -/
structure Frozen (i : ℕ) : Prop where
  large : 81 < a i
  ltIndex : a i < i
  mem_eq : ∀ d : Fin 82, (state i).last.getD d.val 0 = tab d.val

lemma frozen_value {i : ℕ} (h : Frozen i) (hd : digitSum (a i) ≤ 81) :
    a (i+1) = if tab (digitSum (a i)) = 0 then 0 else i - tab (digitSum (a i)) := by
  change (if (state i).last.getD (digitSum (a i)) 0 = 0 then 0 else
    i - (state i).last.getD (digitSum (a i)) 0) = _
  exact congrArg (fun j => if j = 0 then 0 else i-j)
    (h.mem_eq ⟨digitSum (a i), by omega⟩)

lemma frozen_zero {i : ℕ} (h : Frozen i) (hd : digitSum (a i) ≤ 81)
    (hz : tab (digitSum (a i)) = 0) : a (i+1) = 0 := by
  simp [frozen_value h hd, hz]

lemma frozen_step {i : ℕ} (hi : 1001 ≤ i) (h : Frozen i) (hd : digitSum (a i) ≤ 81)
    (hne : tab (digitSum (a i)) ≠ 0) :
    Frozen (i+1) ∧ a (i+1) = i - tab (digitSum (a i)) := by
  have val := (frozen_value h hd).trans (if_neg hne)
  have bound := tab_le hd
  refine ⟨⟨by rw [val]; omega, by rw [val]; omega, ?_⟩, val⟩
  intro d
  change ((state i).last.insert (a i) i).getD d.val 0 = tab d.val
  have hnekey : a i ≠ d.val := by have := h.large; have := d.isLt; omega
  rw [Std.TreeMap.getD_insert, if_neg (fun he => hnekey (Std.LawfulEqCmp.compare_eq_iff_eq.mp he))]
  exact h.mem_eq d

lemma frozen_until (j : ℕ) : 1001 ≤ j → j ≤ 699999879 → Frozen j := by
  induction j with
  | zero => omega
  | succ i ih =>
    intro lo hi
    by_cases hbase : i < 1001
    · obtain rfl : i = 1000 := by omega
      exact ⟨prefix_cert.2.1, prefix_cert.2.2, prefix_cert.1⟩
    · have fr := ih (by omega) (by omega)
      have hd := small_sum (x := a i) (by have := fr.ltIndex; omega)
      exact (frozen_step (by omega) fr (by omega) (tab_pos hd).ne').1

lemma window_start : Frozen 699999879 ∧ 699999879 - 1 - 688 ≤ a 699999879 := by
  have fr := frozen_until 699999878 (by decide) (by decide)
  have hd := small_sum (x := a 699999878) (by have := fr.ltIndex; omega)
  obtain ⟨hnext, hval⟩ := frozen_step (by decide) fr (by omega) (tab_pos hd).ne'
  refine ⟨hnext, ?_⟩
  have hb := tab_le (d := digitSum (a 699999878)) (by omega)
  change 699999879 - 1 - 688 ≤ a (699999878+1)
  rw [hval]
  omega

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

/-- The next list contains each allowed successor. The last list leads to zero. -/
def windowValid (i : ℕ) (current : List ℕ) : List (List ℕ) → Bool
  | [] => current.all fun v => decide (digitSum v ≤ 81 ∧ tab (digitSum v) = 0)
  | next :: rest =>
      (current.all fun v => decide (digitSum v ≤ 81 ∧ tab (digitSum v) ≠ 0 ∧
        i - tab (digitSum v) ∈ next)) && windowValid (i + 1) next rest

lemma windowValid_sound (i : ℕ) (current : List ℕ) (rest : List (List ℕ))
    (hi : 1001 ≤ i) (fr : Frozen i) (hm : a i ∈ current)
    (hc : windowValid i current rest = true) : a (i + rest.length + 1) = 0 := by
  induction rest generalizing i current with
  | nil =>
    change (current.all _) = true at hc
    obtain ⟨hd, hz⟩ : digitSum (a i) ≤ 81 ∧ tab (digitSum (a i)) = 0 :=
      of_decide_eq_true (List.all_eq_true.mp hc _ hm)
    simpa using frozen_zero fr hd hz
  | cons next rest ih =>
    change (_ && windowValid (i + 1) next rest) = true at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hrow, hrest⟩ := hc
    obtain ⟨hd, hn, hm'⟩ : digitSum (a i) ≤ 81 ∧ tab (digitSum (a i)) ≠ 0 ∧
        i - tab (digitSum (a i)) ∈ next := of_decide_eq_true (List.all_eq_true.mp hrow _ hm)
    obtain ⟨fr', hv⟩ := frozen_step hi fr hd hn
    have hmnext : a (i + 1) ∈ next := by simpa only [hv] using hm'
    have hlen : i + (next :: rest).length + 1 = (i + 1) + rest.length + 1 := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact ih (i + 1) next (by omega) fr' hmnext hrest

/- Successor sets from index 699999880 through index 700000441, inclusive. -/
set_option maxRecDepth 10000 in
def windowRows : List (List ℕ) :=
  [ [699999198, 699999201, 699999202, 699999203, 699999205, 699999206, 699999208, 699999211, 699999212, 699999215, 699999216, 699999219, 699999220, 699999221, 699999222, 699999226, 699999237, 699999438, 699999440, 699999444, 699999475, 699999556, 699999697, 699999718],
    [699999204, 699999207, 699999212, 699999216, 699999222, 699999227, 699999238, 699999439, 699999441, 699999445, 699999557, 699999698, 699999719],
    [699999203, 699999208, 699999217, 699999218, 699999222, 699999477, 699999558, 699999699],
    [699999201, 699999206, 699999218, 699999478, 699999700, 699999721],
    [699999223, 699999225, 699999444, 699999448, 699999479, 699999722],
    [699999207, 699999211, 699999242, 699999445, 699999480, 699999561],
    [699999226, 699999232, 699999243, 699999450, 699999562],
    [699999227, 699999447, 699999563, 699999725],
    [699999216, 699999446, 699999483],
    [699999217, 699999447, 699999565],
    [699999216, 699999448, 699999728],
    [699999217, 699999227, 699999567],
    [699999215, 699999487, 699999730],
    [699999232, 699999457, 699999731],
    [699999220, 699999454, 699999489],
    [699999227, 699999235, 699999241],
    [699999456, 699999491, 699999734],
    [699999225, 699999455],
    [699999226, 699999574],
    [699999225, 699999737],
    [699999236, 699999576],
    [699999224, 699999496],
    [699999241, 699999466],
    [699999229, 699999463],
    [699999244],
    [699999743],
    [699999234],
    [699999583],
    [699999234],
    [699999585],
    [699999233],
    [699999475],
    [699999238],
    [699999253],
    [699999752],
    [699999243],
    [699999592],
    [699999243],
    [699999594],
    [699999242],
    [699999484],
    [699999247],
    [699999262],
    [699999761],
    [699999252],
    [699999601],
    [699999486],
    [699999250],
    [699999488],
    [699999251],
    [699999494],
    [699999267],
    [699999490],
    [699999273],
    [699999291],
    [699999292],
    [699999276],
    [699999495],
    [699999261],
    [699999615],
    [699999297],
    [699999264],
    [699999299],
    [699999265],
    [699999284],
    [699999273],
    [699999303],
    [699999282],
    [699999305],
    [699999513],
    [699999626],
    [699999279],
    [699999275],
    [699999281],
    [699999549],
    [699999278],
    [699999292],
    [699999297],
    [699999281],
    [699999554],
    [699999288],
    [699999284],
    [699999290],
    [699999558],
    [699999287],
    [699999301],
    [699999312],
    [699999302],
    [699999785],
    [699999291],
    [699999327],
    [699999328],
    [699999312],
    [699999308],
    [699999569],
    [699999297],
    [699999299],
    [699999299],
    [699999300],
    [699999320],
    [699999797],
    [699999302],
    [699999799],
    [699999308],
    [699999579],
    [699999317],
    [699999581],
    [699999315],
    [699999664],
    [699999315],
    [699999666],
    [699999314],
    [699999556],
    [699999319],
    [699999334],
    [699999833],
    [699999324],
    [699999673],
    [699999324],
    [699999675],
    [699999323],
    [699999565],
    [699999328],
    [699999343],
    [699999842],
    [699999333],
    [699999682],
    [699999333],
    [699999684],
    [699999332],
    [699999574],
    [699999337],
    [699999352],
    [699999851],
    [699999342],
    [699999691],
    [699999342],
    [699999693],
    [699999341],
    [699999583],
    [699999346],
    [699999361],
    [699999860],
    [699999351],
    [699999700],
    [699999585],
    [699999349],
    [699999353],
    [699999623],
    [699999624],
    [699999387],
    [699999354],
    [699999389],
    [699999355],
    [699999374],
    [699999363],
    [699999393],
    [699999595],
    [699999377],
    [699999375],
    [699999598],
    [699999372],
    [699999399],
    [699999375],
    [699999602],
    [699999609],
    [699999604],
    [699999885],
    [699999380],
    [699999644],
    [699999378],
    [699999374],
    [699999380],
    [699999648],
    [699999377],
    [699999391],
    [699999396],
    [699999380],
    [699999653],
    [699999387],
    [699999383],
    [699999389],
    [699999384],
    [699999621],
    [699999740],
    [699999660],
    [699999423],
    [699999743],
    [699999396],
    [699999392],
    [699999398],
    [699999393],
    [699999630],
    [699999749],
    [699999396],
    [699999398],
    [699999398],
    [699999399],
    [699999410],
    [699999896],
    [699999401],
    [699999898],
    [699999407],
    [699999678],
    [699999416],
    [699999680],
    [699999414],
    [699999763],
    [699999414],
    [699999765],
    [699999413],
    [699999655],
    [699999418],
    [699999433],
    [699999932],
    [699999423],
    [699999772],
    [699999423],
    [699999774],
    [699999422],
    [699999664],
    [699999427],
    [699999442],
    [699999941],
    [699999432],
    [699999781],
    [699999432],
    [699999783],
    [699999431],
    [699999673],
    [699999436],
    [699999451],
    [699999950],
    [699999441],
    [699999790],
    [699999441],
    [699999792],
    [699999440],
    [699999682],
    [699999445],
    [699999460],
    [699999959],
    [699999443],
    [699999718],
    [699999450],
    [699999801],
    [699999802],
    [699999965],
    [699999450],
    [699999805],
    [699999470],
    [699999726],
    [699999690],
    [699999691],
    [699999460],
    [699999973],
    [699999475],
    [699999463],
    [699999478],
    [699999478],
    [699999479],
    [699999463],
    [699999482],
    [699999471],
    [699999501],
    [699999480],
    [699999503],
    [699999711],
    [699999824],
    [699999477],
    [699999473],
    [699999479],
    [699999474],
    [699999711],
    [699999830],
    [699999750],
    [699999513],
    [699999833],
    [699999486],
    [699999482],
    [699999488],
    [699999483],
    [699999720],
    [699999839],
    [699999486],
    [699999488],
    [699999488],
    [699999489],
    [699999500],
    [699999986],
    [699999491],
    [699999499],
    [699999503],
    [699999737],
    [699999510],
    [699999510],
    [699999511],
    [699999737],
    [699999514],
    [700000017],
    [699999574],
    [699999507],
    [699999539],
    [699999519],
    [699999742],
    [699999525],
    [699999543],
    [699999544],
    [699999528],
    [699999747],
    [699999513],
    [699999867],
    [699999524],
    [699999788],
    [699999515],
    [699999790],
    [699999522],
    [699999873],
    [699999521],
    [699999763],
    [699999526],
    [699999541],
    [700000040],
    [699999627],
    [699999762],
    [699999763],
    [699999532],
    [700000045],
    [699999607],
    [699999549],
    [699999533],
    [699999806],
    [699999540],
    [699999889],
    [699999539],
    [699999551],
    [699999811],
    [700000055],
    [699999609],
    [699999777],
    [699999552],
    [699999578],
    [699999544],
    [699999563],
    [699999552],
    [699999582],
    [699999784],
    [699999566],
    [699999564],
    [699999787],
    [699999561],
    [699999588],
    [699999564],
    [699999791],
    [699999570],
    [699999592],
    [699999562],
    [699999577],
    [699999577],
    [699999578],
    [699999562],
    [699999581],
    [699999570],
    [699999600],
    [699999579],
    [699999577],
    [699999585],
    [699999570],
    [699999605],
    [699999844],
    [699999576],
    [699999574],
    [699999578],
    [699999575],
    [699999590],
    [699999583],
    [699999582],
    [699999815],
    [699999586],
    [699999598],
    [699999591],
    [699999819],
    [699999585],
    [699999586],
    [699999603],
    [699999941],
    [699999594],
    [699999590],
    [699999596],
    [699999591],
    [699999828],
    [699999594],
    [699999595],
    [699999612],
    [699999950],
    [699999603],
    [699999952],
    [699999603],
    [699999954],
    [699999602],
    [699999844],
    [699999607],
    [699999622],
    [700000121],
    [699999708],
    [699999843],
    [699999844],
    [699999613],
    [700000126],
    [699999688],
    [699999621],
    [699999967],
    [699999623],
    [699999888],
    [699999612],
    [699999971],
    [699999632],
    [699999892],
    [699999637],
    [699999625],
    [699999640],
    [700000139],
    [699999939],
    [699999635],
    [699999632],
    [699999900],
    [699999982],
    [699999646],
    [699999634],
    [699999649],
    [699999649],
    [699999650],
    [699999907],
    [699999639],
    [699999637],
    [699999641],
    [699999911],
    [699999912],
    [699999675],
    [699999642],
    [699999677],
    [699999643],
    [699999662],
    [699999651],
    [699999681],
    [699999883],
    [699999665],
    [699999663],
    [699999886],
    [699999660],
    [699999687],
    [699999663],
    [699999890],
    [699999669],
    [699999666],
    [699999658],
    [699999675],
    [699999660],
    [699999695],
    [699999661],
    [699999680],
    [699999669],
    [699999674],
    [699999679],
    [699999675],
    [699999668],
    [699999668],
    [699999669],
    [699999680],
    [699999677],
    [699999672],
    [699999909],
    [699999675],
    [699999676],
    [699999693],
    [699999678],
    [699999688],
    [699999688],
    [699999689],
    [699999680],
    [699999688],
    [699999692],
    [699999698],
    [699999684],
    [699999687],
    [699999697],
    [699999697],
    [699999698],
    [699999689],
    [699999690],
    [699999928],
    [699999710],
    [699999936],
    [699999696],
    [699999706],
    [699999715],
    [699999716],
    [699999705],
    [699999735],
    [699999937],
    [699999719],
    [699999717],
    [699999940],
    [699999723],
    [699999741],
    [699999742],
    [699999726],
    [699999945],
    [699999711],
    [700000065],
    [699999787],
    [699999722],
    [699999987],
    [699999711],
    [700000070],
    [699999788],
    [699999717],
    [699999955],
    [699999737],
    [699999735],
    [699999958],
    [699999732],
    [699999759],
    [699999735],
    [699999962],
    [699999741],
    [699999763],
    [699999733],
    [699999748],
    [699999748],
    [699999749],
    [699999733],
    [699999752],
    [699999741],
    [699999771],
    [699999973],
    [699999755],
    [699999753],
    [699999976],
    [699999750],
    [699999777],
    [699999753],
    [699999980],
    [699999759],
    [699999756],
    [699999748],
    [699999765],
    [699999750],
    [699999785],
    [699999751],
    [699999770],
    [699999759],
    [699999764],
    [699999769],
    [699999765],
    [699999758],
    [699999758],
    [699999759],
    [699999770],
    [699999767],
    [699999762],
    [699999999] ]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem window_checked : windowValid 699999879 (List.range' 699999190 689) windowRows = true := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma end_zero (fr : Frozen 699999879) (bound : 699999879 - 1 - 688 ≤ a 699999879) :
    a 700000442 = 0 := by
  have hm : a 699999879 ∈ List.range' 699999190 689 :=
    List.mem_range'_1.mpr ⟨bound, fr.ltIndex⟩
  have h := windowValid_sound 699999879 _ windowRows (by decide) fr hm window_checked
  have hlen : windowRows.length = 562 := by decide +kernel
  rw [hlen] at h
  exact h

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

/-- Every time represented in a valid candidate trace retains the frozen table. -/
lemma windowValid_frozen (i : ℕ) (current : List ℕ) (rest : List (List ℕ))
    (hi : 1001 ≤ i) (fr : Frozen i) (hm : a i ∈ current)
    (hc : windowValid i current rest = true) {n : ℕ} (lo : i ≤ n)
    (up : n ≤ i + rest.length) : Frozen n := by
  induction rest generalizing i current with
  | nil =>
    have heq : n = i := by simpa only [List.length_nil, Nat.add_zero] using le_antisymm up lo
    exact heq ▸ fr
  | cons next rest ih =>
    by_cases heq : n = i
    · exact heq ▸ fr
    · change (_ && windowValid (i + 1) next rest) = true at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hrow, hrest⟩ := hc
      obtain ⟨hd, hn, hm'⟩ : digitSum (a i) ≤ 81 ∧ tab (digitSum (a i)) ≠ 0 ∧
          i - tab (digitSum (a i)) ∈ next := of_decide_eq_true (List.all_eq_true.mp hrow _ hm)
      obtain ⟨fr', hv⟩ := frozen_step hi fr hd hn
      apply ih (i + 1) next (by omega) fr' (by simpa only [hv] using hm') hrest (by omega)
      simp only [List.length_cons] at up
      omega

set_option maxRecDepth 10000 in
lemma window_positive {n : ℕ} (lo : 699999879 ≤ n) (hi : n < 700000442) : 0 < a n := by
  obtain ⟨fr, bound⟩ := window_start
  have hm : a 699999879 ∈ List.range' 699999190 689 :=
    List.mem_range'_1.mpr ⟨bound, fr.ltIndex⟩
  have hlen : windowRows.length = 562 := by decide +kernel
  have up : n ≤ 699999879 + windowRows.length := by omega
  have hn := windowValid_frozen 699999879 _ windowRows (by decide) fr hm window_checked lo up
  exact (by decide : 0 < 81).trans hn.large

end A398259Cert

namespace A398259Cert

open OMA.S_oeis_a398259

/-- All zero positions from the first index up to and including the new one. -/
theorem zeros_through_counterexample :
    (Finset.Icc 1 700000442).filter (fun n => a n = 0) =
      insert 700000442 zeroPositions := by
  have short : ∀ k ∈ zeroPositions, 1 ≤ k ∧ k ≤ 541 := by decide
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨lo, hi⟩, hz⟩
    by_cases ht : n = 700000442
    · exact Or.inl ht
    right
    by_cases hp : n ≤ 1001
    · exact (prefix_zeros lo hp).mp hz
    by_cases hm : n ≤ 699999879
    · have fr := frozen_until n (by omega) hm
      have := fr.large
      omega
    · have := window_positive (by omega : 699999879 ≤ n) (by omega)
      omega
  · rintro (rfl | hmem)
    · exact ⟨⟨by decide, by decide⟩, end_zero window_start.1 window_start.2⟩
    · have bounds := short n hmem
      exact ⟨⟨bounds.1, by omega⟩, (prefix_zeros bounds.1 (by omega)).mpr hmem⟩

/-- The zero at index 700000442 is the 27th zero. -/
theorem zero_count : ((Finset.Icc 1 700000442).filter (fun n => a n = 0)).card = 27 := by
  rw [zeros_through_counterexample]
  decide

end A398259Cert

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a398259.main) := by
  intro h
  obtain ⟨fr, hb⟩ := A398259Cert.window_start
  have hz := A398259Cert.end_zero fr hb
  have hmem := (h.1 700000442 (by decide)).mp hz
  exact (by decide : 700000442 ∉ OMA.S_oeis_a398259.zeroPositions) hmem
