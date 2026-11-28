import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A 1,604-point three-term-progression-free subset of the cyclic group of order 75,625

The 40-digit alphabet is Gavin Theobald's cyclic set, recorded in J. Wróblewski's
non-averaging sets database (https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT).
The construction draws on Left to Solve notes #183555 and #186377.

The base has 40 low digits. For each low digit, the high digits are a translate of
one 40-point alphabet modulo 275. The four extra points are 19, 133, 163 and 197.
The finite certificate checks the possible modular completions for each extra point.
`ExplicitCyclic1604.certificate` gives the cardinality and Mathlib's `ThreeAPFree` property.
-/

namespace CyclicAPCertificate

/-- Actual digits are equal whenever their sums satisfy the three-term relation modulo `m`. -/
def freeDigits (m : ℕ) (d : Set ℕ) : Prop :=
  ∀ a ∈ d, ∀ b ∈ d, ∀ c ∈ d, a + c ≡ b + b [MOD m] → a = b ∧ b = c

/-- Reduction modulo `m` fixes the low digits before one cancels a copy of `m`.
The two digit alphabets may differ. -/
theorem free_two_digits {m : ℕ} (hm : m ≠ 0) {low : Set ℕ} {high : ℕ → Set ℕ}
    (hl : freeDigits m low) (hh : ∀ a ∈ low, freeDigits m (high a)) :
    freeDigits (m*m) {x | ∃ a ∈ low, ∃ b ∈ high a, x = a + m*b} := by
  rintro _ ⟨a, ha, A, hA, rfl⟩ _ ⟨b, hb, B, hB, rfl⟩ _ ⟨c, hc, C, hC, rfl⟩ habc
  have expr (p q P Q : ℕ) : (p + m*P) + (q + m*Q) = (p+q) + m*(P+Q) := by ring
  rw [expr, expr] at habc
  have hlow := habc.of_dvd (dvd_mul_right m m)
  rw [Nat.mul_comm m (A+C), Nat.add_mul_modulus_modEq_iff,
    Nat.mul_comm m (B+B), Nat.modEq_add_mul_modulus_iff] at hlow
  obtain ⟨rfl, rfl⟩ := hl _ ha _ hb _ hc hlow
  have hhigh : A+C ≡ B+B [MOD m] :=
    Nat.ModEq.mul_left_cancel' hm (Nat.ModEq.add_left_cancel' _ habc)
  obtain ⟨rfl, rfl⟩ := hh _ hc _ hA _ hB _ hC hhigh
  exact ⟨rfl, rfl⟩

/-- Translating a digit alphabet and taking canonical residues preserves its property. -/
theorem free_shift {m : ℕ} {d : Set ℕ} (free : freeDigits m d) (s : ℕ) :
    freeDigits m {x | ∃ a ∈ d, x = (a+s)%m} := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
  have full := ((Nat.mod_modEq (a+s) m).add (Nat.mod_modEq (c+s) m)).symm.trans
    (h.trans ((Nat.mod_modEq (b+s) m).add (Nat.mod_modEq (b+s) m)))
  have rearrange (u v : ℕ) : (u+s)+(v+s) = (u+v)+(s+s) := by ring
  rw [rearrange, rearrange] at full
  obtain ⟨rfl, rfl⟩ := free _ ha _ hb _ hc (Nat.ModEq.add_right_cancel' _ full)
  exact ⟨rfl, rfl⟩

/-- The natural-number digit certificate implies Mathlib's modular AP-free predicate. -/
theorem free_zmod_image {m : ℕ} {d : Set ℕ} (h : freeDigits m d) :
    ThreeAPFree ((fun n : ℕ => (n : ZMod m)) '' d) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
  have h' : ((a+c : ℕ) : ZMod m) = ((b+b : ℕ) : ZMod m) := by simpa only [Nat.cast_add] using habc
  exact congrArg (fun n : ℕ => (n : ZMod m)) (h _ ha _ hb _ hc ((ZMod.natCast_eq_natCast_iff _ _ _).mp h')).1

/-- Inserting `x` only requires two modular completion lookups for each old point. -/
theorem free_insert_of_completions {α : Type*} [AddCommGroup α] {s : Set α}
    (free : ThreeAPFree s) (x : α)
    (clean : ∀ y ∈ s, y ≠ x → x+x-y ∉ insert x s ∧ y+y-x ∉ insert x s) :
    ThreeAPFree (insert x s) := by
  intro a ha b hb c hc h
  by_contra ne
  have right (z : α) (hz : a+c = z+z) : z+z-a = c := by rw [← hz]; abel
  rcases ha with rfl | ha
  · have bOld : b ∈ s := hb.resolve_left (Ne.symm ne)
    exact (clean b bOld (Ne.symm ne)).2 (right _ h ▸ hc)
  rcases hb with rfl | hb
  · exact (clean a ha ne).1 (right _ h ▸ hc)
  rcases hc with rfl | hc
  · by_cases eq : b = c
    · subst b
      exact ne (add_right_cancel h)
    · have hm : b+b-c = a := by rw [← h]; abel
      exact (clean b hb eq).2 (hm ▸ Or.inr ha)
  · exact ne (free ha hb hc h)

/-- The predicate `has` can use a digit table or an indexed bitset. It recognizes the old list. -/
def insertionCheck {α : Type*} [AddCommGroup α] [DecidableEq α]
    (old : List α) (has : α → Bool) (x : α) : Bool :=
  old.all fun y => decide (y = x ∨
    ((x+x-y ≠ x ∧ has (x+x-y) = false) ∧ (y+y-x ≠ x ∧ has (y+y-x) = false)))

theorem insertionCheck_sound {α : Type*} [AddCommGroup α] [DecidableEq α]
    (old : List α) (has : α → Bool) (x : α)
    (covers : old.all has = true)
    (free : ThreeAPFree {a | a ∈ old}) (checked : insertionCheck old has x = true) :
    ThreeAPFree {a | a ∈ x :: old} := by
  have go : ThreeAPFree (insert x {a | a ∈ old}) := by
    apply free_insert_of_completions free
    intro y hy hyx
    have h := List.all_eq_true.mp checked y hy
    have pair := (of_decide_eq_true h).resolve_left hyx
    constructor
    · rintro (eq | inside)
      · exact pair.1.1 eq
      · simpa [pair.1.2] using List.all_eq_true.mp covers _ inside
    · rintro (eq | inside)
      · exact pair.2.1 eq
      · simpa [pair.2.2] using List.all_eq_true.mp covers _ inside
  simpa only [List.mem_cons, Set.insert_def, Set.union_def, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] using go

/-- Finite Boolean certificate for the base digit alphabet. -/
def digitCheck (m : ℕ) (d : List ℕ) : Bool :=
  d.all fun a => d.all fun b => d.all fun c =>
    decide ((a+c)%m ≠ (b+b)%m ∨ (a = b ∧ b = c))

theorem digitCheck_sound {m : ℕ} {d : List ℕ} (h : digitCheck m d = true) :
    freeDigits m {a | a ∈ d} := by
  intro a ha b hb c hc hmod
  have ha' := List.all_eq_true.mp h a ha
  have hb' := List.all_eq_true.mp ha' b hb
  have hc' := List.all_eq_true.mp hb' c hc
  exact (of_decide_eq_true hc').resolve_left (fun ne => ne hmod)

def shiftedRows (m : ℕ) (d : List ℕ) (shift : ℕ → ℕ) : List (ZMod (m*m)) :=
  d.flatMap fun a => d.map fun b => ((a + m*((b+shift a)%m) : ℕ) : ZMod (m*m))

theorem shiftedRows_free {m : ℕ} (hm : m ≠ 0) (d : List ℕ) (shift : ℕ → ℕ)
    (hd : digitCheck m d = true) : ThreeAPFree {x | x ∈ shiftedRows m d shift} := by
  have base := digitCheck_sound hd
  have rows := free_two_digits hm base (fun a _ => free_shift base (shift a))
  apply ThreeAPFree.mono _ (free_zmod_image rows)
  intro x hx
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  exact ⟨_, ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩

end CyclicAPCertificate

namespace ExplicitCyclic1604
open CyclicAPCertificate
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000

def digits : List ℕ := [0,7,8,10,17,22,23,28,40,42,43,45,53,54,59,60,87,88,93,94,102,104,105,107,119,124,125,130,137,139,140,147,177,183,199,209,213,223,239,245]

def shifts (a : ℕ) : ℕ :=
  if a < 102 then
    if a < 43 then
      if a < 22 then
        if a < 8 then
          if a < 7 then
            if a = 0 then 120 else 0
          else
            if a = 7 then 5 else 0
        else
          if a < 10 then
            if a = 8 then 175 else 0
          else
            if a < 17 then
              if a = 10 then 63 else 0
            else
              if a = 17 then 177 else 0
      else
        if a < 28 then
          if a < 23 then
            if a = 22 then 44 else 0
          else
            if a = 23 then 64 else 0
        else
          if a < 40 then
            if a = 28 then 175 else 0
          else
            if a < 42 then
              if a = 40 then 230 else 0
            else
              if a = 42 then 30 else 0
    else
      if a < 60 then
        if a < 53 then
          if a < 45 then
            if a = 43 then 64 else 0
          else
            if a = 45 then 174 else 0
        else
          if a < 54 then
            if a = 53 then 64 else 0
          else
            if a < 59 then
              if a = 54 then 141 else 0
            else
              if a = 59 then 204 else 0
      else
        if a < 88 then
          if a < 87 then
            if a = 60 then 35 else 0
          else
            if a = 87 then 64 else 0
        else
          if a < 93 then
            if a = 88 then 64 else 0
          else
            if a < 94 then
              if a = 93 then 64 else 0
            else
              if a = 94 then 10 else 0
  else
    if a < 140 then
      if a < 124 then
        if a < 105 then
          if a < 104 then
            if a = 102 then 172 else 0
          else
            if a = 104 then 119 else 0
        else
          if a < 107 then
            if a = 105 then 119 else 0
          else
            if a < 119 then
              if a = 107 then 258 else 0
            else
              if a = 119 then 229 else 0
      else
        if a < 130 then
          if a < 125 then
            if a = 124 then 63 else 0
          else
            if a = 125 then 64 else 0
        else
          if a < 137 then
            if a = 130 then 221 else 0
          else
            if a < 139 then
              if a = 137 then 263 else 0
            else
              if a = 139 then 105 else 0
    else
      if a < 209 then
        if a < 177 then
          if a < 147 then
            if a = 140 then 9 else 0
          else
            if a = 147 then 229 else 0
        else
          if a < 183 then
            if a = 177 then 49 else 0
          else
            if a < 199 then
              if a = 183 then 71 else 0
            else
              if a = 199 then 91 else 0
      else
        if a < 223 then
          if a < 213 then
            if a = 209 then 63 else 0
          else
            if a = 213 then 9 else 0
        else
          if a < 239 then
            if a = 223 then 119 else 0
          else
            if a < 245 then
              if a = 239 then 9 else 0
            else
              if a = 245 then 66 else 0

def extras : List (ZMod 75625) := [19,133,163,197]

def base : List (ZMod 75625) := shiftedRows 275 digits shifts

def points : List (ZMod 75625) := extras.reverse ++ base

/-- One bit per high digit, indexed by low digit, for the proposed final set. -/
def mask (a : ℕ) : ℕ :=
  if a < 104 then
    if a < 43 then
      if a < 19 then
        if a < 8 then
          if a < 7 then
            if a = 0 then 240154688021974103634858732731402492600163996669625891057643898752436644083662848 else 0
          else
            if a = 7 then 1837521379176269328175391143386349554808752235981785813857734704914967343136 else 0
        else
          if a < 10 then
            if a = 8 then 1445085273765823522027702882304585594270828501146790847820075096637397578524655796 else 0
          else
            if a < 17 then
              if a = 10 then 7595961168813001632047645940194682689198690521292565534334748474762051908580411394 else 0
            else
              if a = 17 then 5780341095063294088110811529218342377083314004587163391280300386549590314098623184 else 0
      else
        if a < 28 then
          if a < 22 then
            if a = 19 then 1 else 0
          else
            if a < 23 then
              if a = 22 then 237388271082648432936496879676479100493370793947790108958680281157251964231237888 else 0
            else
              if a = 23 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
        else
          if a < 40 then
            if a = 28 then 1445085273765823522027702882304585594270828501146790847820075096637397578524655796 else 0
          else
            if a < 42 then
              if a = 40 then 24663273778795696799517369770090873571175208885899077481560951290019745352007074561 else 0
            else
              if a = 42 then 948583284062311719713661605924550032485336186719425290534879025768578584814813185 else 0
    else
      if a < 60 then
        if a < 53 then
          if a < 45 then
            if a = 43 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
          else
            if a = 45 then 722542636882911761013851441152292797135414250573395423910037548318698789262327898 else 0
        else
          if a < 54 then
            if a = 53 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
          else
            if a < 59 then
              if a = 54 then 3973985138773750180761721128923614375152919432105798787650331659077073891405865064 else 0
            else
              if a = 59 then 45160186939668628578851019221530077162408209135293125086878955949571505865818112 else 0
      else
        if a < 93 then
          if a < 87 then
            if a = 60 then 30354665089993975030837171389585601039530757975021609297116128824594514714074021920 else 0
          else
            if a < 88 then
              if a = 87 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
            else
              if a = 88 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
        else
          if a < 94 then
            if a = 93 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
          else
            if a < 102 then
              if a = 94 then 58800684133640618501612516588363185753880071551417146043447510557278954980352 else 0
            else
              if a = 102 then 30534837100247744673370055154405556115571460422833028875537078289250054153646964758 else 0
  else
    if a < 147 then
      if a < 125 then
        if a < 107 then
          if a < 105 then
            if a = 104 then 120077344010987051817429366365701246300081998334812945528821949376218322041831424 else 0
          else
            if a = 105 then 120077344010987051817429366365701246300081998334812945528821949376218322041831424 else 0
        else
          if a < 119 then
            if a = 107 then 652604214941952176643538021097782499933847805447405180377909057411187618388904033 else 0
          else
            if a < 124 then
              if a = 119 then 42685838330424865132875277179162919701875211303139218760340044547180252132334920064 else 0
            else
              if a = 124 then 7595961168813001632047645940194682689198690521292565534334748474762051908580411394 else 0
      else
        if a < 137 then
          if a < 130 then
            if a = 125 then 15191922337626003264095291880389365378397381042585131068669496949524103817160822788 else 0
          else
            if a < 133 then
              if a = 130 then 30520942997005238862541886345598588071373056904342567592842147201182802316223316065 else 0
            else
              if a = 133 then 1 else 0
        else
          if a < 139 then
            if a = 137 then 20883334878142469652593216675129039997883129774316965772093089837158003788444929056 else 0
          else
            if a < 140 then
              if a = 139 then 7328939453795596424403647849469070208745239156177547944874386558607075319936 else 0
            else
              if a = 140 then 29400342066820309250806258294181592876940035775708573021723755278639477490176 else 0
    else
      if a < 199 then
        if a < 177 then
          if a < 163 then
            if a = 147 then 42685838330424865132875277179162919701875211303139218760340044547180252132334920064 else 0
          else
            if a = 163 then 1 else 0
        else
          if a < 183 then
            if a = 177 then 7596424674644749853967900149647331215787865406329283486677768997032062855399612416 else 0
          else
            if a < 197 then
              if a = 183 then 1897166990399346884735453866319861792457934398757255537883199800181003391376818720 else 0
            else
              if a = 197 then 1 else 0
      else
        if a < 223 then
          if a < 209 then
            if a = 199 then 30828485838990386834280742932038486546416921897113129558206101957824066205564043264 else 0
          else
            if a < 213 then
              if a = 209 then 7595961168813001632047645940194682689198690521292565534334748474762051908580411394 else 0
            else
              if a = 213 then 29400342066820309250806258294181592876940035775708573021723755278639477490176 else 0
        else
          if a < 239 then
            if a = 223 then 120077344010987051817429366365701246300081998334812945528821949376218322041831424 else 0
          else
            if a < 245 then
              if a = 239 then 29400342066820309250806258294181592876940035775708573021723755278639477490176 else 0
            else
              if a = 245 then 59286468449979590147982933322495681014310449961164235558849993755656355980525585 else 0

def member (z : ZMod 75625) : Bool := (mask (z.val%275)).testBit (z.val/275)

/-- Boolean checks below are divided by low digit, so the kernel reduces small closed expressions. -/



def row (a : ℕ) : List (ZMod 75625) := digits.map fun b => ((a + 275*((b+shifts a)%275) : ℕ) : ZMod 75625)

def good (x y : ZMod 75625) : Bool := decide (y = x ∨ ((x+x-y ≠ x ∧ member (x+x-y) = false) ∧ (y+y-x ≠ x ∧ member (y+y-x) = false)))

def seedMask : ℕ := 57422543099258416505480973230823423587773507374430806683054209528592729473

def seedPairRow (a : ℕ) : Bool := digits.all fun b =>
  decide (a = b ∨ seedMask.testBit ((2 * b + 275 - a) % 275) = false)

theorem seedPairRows : digits.all seedPairRow = true := by decide +kernel

theorem digits_verified : digitCheck 275 digits = true := by
  have bounded : digits.all (fun a => decide (a < 275)) = true := by decide
  have marked : digits.all seedMask.testBit = true := by decide +kernel
  simp only [digitCheck, List.all_eq_true]
  intro a ha b hb c hc
  apply decide_eq_true
  by_cases h : (a + c) % 275 = (b + b) % 275
  · have ha' := of_decide_eq_true (List.all_eq_true.mp bounded a ha)
    have hc' := of_decide_eq_true (List.all_eq_true.mp bounded c hc)
    have hb' := of_decide_eq_true (List.all_eq_true.mp bounded b hb)
    have matched : (2 * b + 275 - a) % 275 = c := by omega
    have row : seedPairRow a = true := List.all_eq_true.mp seedPairRows a ha
    rcases of_decide_eq_true (List.all_eq_true.mp row b hb) with same | absent
    · exact Or.inr ⟨same, by omega⟩
    · rw [matched, List.all_eq_true.mp marked c hc] at absent
      contradiction
  · exact Or.inl h


private theorem covered_0 : (row 0).all member = true := by decide +kernel

private theorem covered_7 : (row 7).all member = true := by decide +kernel

private theorem covered_8 : (row 8).all member = true := by decide +kernel

private theorem covered_10 : (row 10).all member = true := by decide +kernel

private theorem covered_17 : (row 17).all member = true := by decide +kernel

private theorem covered_22 : (row 22).all member = true := by decide +kernel

private theorem covered_23 : (row 23).all member = true := by decide +kernel

private theorem covered_28 : (row 28).all member = true := by decide +kernel

private theorem covered_40 : (row 40).all member = true := by decide +kernel

private theorem covered_42 : (row 42).all member = true := by decide +kernel

private theorem covered_43 : (row 43).all member = true := by decide +kernel

private theorem covered_45 : (row 45).all member = true := by decide +kernel

private theorem covered_53 : (row 53).all member = true := by decide +kernel

private theorem covered_54 : (row 54).all member = true := by decide +kernel

private theorem covered_59 : (row 59).all member = true := by decide +kernel

private theorem covered_60 : (row 60).all member = true := by decide +kernel

private theorem covered_87 : (row 87).all member = true := by decide +kernel

private theorem covered_88 : (row 88).all member = true := by decide +kernel

private theorem covered_93 : (row 93).all member = true := by decide +kernel

private theorem covered_94 : (row 94).all member = true := by decide +kernel

private theorem covered_102 : (row 102).all member = true := by decide +kernel

private theorem covered_104 : (row 104).all member = true := by decide +kernel

private theorem covered_105 : (row 105).all member = true := by decide +kernel

private theorem covered_107 : (row 107).all member = true := by decide +kernel

private theorem covered_119 : (row 119).all member = true := by decide +kernel

private theorem covered_124 : (row 124).all member = true := by decide +kernel

private theorem covered_125 : (row 125).all member = true := by decide +kernel

private theorem covered_130 : (row 130).all member = true := by decide +kernel

private theorem covered_137 : (row 137).all member = true := by decide +kernel

private theorem covered_139 : (row 139).all member = true := by decide +kernel

private theorem covered_140 : (row 140).all member = true := by decide +kernel

private theorem covered_147 : (row 147).all member = true := by decide +kernel

private theorem covered_177 : (row 177).all member = true := by decide +kernel

private theorem covered_183 : (row 183).all member = true := by decide +kernel

private theorem covered_199 : (row 199).all member = true := by decide +kernel

private theorem covered_209 : (row 209).all member = true := by decide +kernel

private theorem covered_213 : (row 213).all member = true := by decide +kernel

private theorem covered_223 : (row 223).all member = true := by decide +kernel

private theorem covered_239 : (row 239).all member = true := by decide +kernel

private theorem covered_245 : (row 245).all member = true := by decide +kernel

private theorem covered_all : digits.all (fun a => (row a).all member) = true := by

  simp only [digits, List.all_cons, List.all_nil, covered_0, covered_7, covered_8, covered_10, covered_17, covered_22, covered_23, covered_28, covered_40, covered_42, covered_43, covered_45, covered_53, covered_54, covered_59, covered_60, covered_87, covered_88, covered_93, covered_94, covered_102, covered_104, covered_105, covered_107, covered_119, covered_124, covered_125, covered_130, covered_137, covered_139, covered_140, covered_147, covered_177, covered_183, covered_199, covered_209, covered_213, covered_223, covered_239, covered_245, Bool.and_true]

private theorem base_covered : base.all member = true := by

  change (digits.flatMap row).all member = true

  rw [List.all_flatMap]

  exact covered_all

private theorem good_19_0 : (row 0).all (good 19) = true := by decide +kernel

private theorem good_19_7 : (row 7).all (good 19) = true := by decide +kernel

private theorem good_19_8 : (row 8).all (good 19) = true := by decide +kernel

private theorem good_19_10 : (row 10).all (good 19) = true := by decide +kernel

private theorem good_19_17 : (row 17).all (good 19) = true := by decide +kernel

private theorem good_19_22 : (row 22).all (good 19) = true := by decide +kernel

private theorem good_19_23 : (row 23).all (good 19) = true := by decide +kernel

private theorem good_19_28 : (row 28).all (good 19) = true := by decide +kernel

private theorem good_19_40 : (row 40).all (good 19) = true := by decide +kernel

private theorem good_19_42 : (row 42).all (good 19) = true := by decide +kernel

private theorem good_19_43 : (row 43).all (good 19) = true := by decide +kernel

private theorem good_19_45 : (row 45).all (good 19) = true := by decide +kernel

private theorem good_19_53 : (row 53).all (good 19) = true := by decide +kernel

private theorem good_19_54 : (row 54).all (good 19) = true := by decide +kernel

private theorem good_19_59 : (row 59).all (good 19) = true := by decide +kernel

private theorem good_19_60 : (row 60).all (good 19) = true := by decide +kernel

private theorem good_19_87 : (row 87).all (good 19) = true := by decide +kernel

private theorem good_19_88 : (row 88).all (good 19) = true := by decide +kernel

private theorem good_19_93 : (row 93).all (good 19) = true := by decide +kernel

private theorem good_19_94 : (row 94).all (good 19) = true := by decide +kernel

private theorem good_19_102 : (row 102).all (good 19) = true := by decide +kernel

private theorem good_19_104 : (row 104).all (good 19) = true := by decide +kernel

private theorem good_19_105 : (row 105).all (good 19) = true := by decide +kernel

private theorem good_19_107 : (row 107).all (good 19) = true := by decide +kernel

private theorem good_19_119 : (row 119).all (good 19) = true := by decide +kernel

private theorem good_19_124 : (row 124).all (good 19) = true := by decide +kernel

private theorem good_19_125 : (row 125).all (good 19) = true := by decide +kernel

private theorem good_19_130 : (row 130).all (good 19) = true := by decide +kernel

private theorem good_19_137 : (row 137).all (good 19) = true := by decide +kernel

private theorem good_19_139 : (row 139).all (good 19) = true := by decide +kernel

private theorem good_19_140 : (row 140).all (good 19) = true := by decide +kernel

private theorem good_19_147 : (row 147).all (good 19) = true := by decide +kernel

private theorem good_19_177 : (row 177).all (good 19) = true := by decide +kernel

private theorem good_19_183 : (row 183).all (good 19) = true := by decide +kernel

private theorem good_19_199 : (row 199).all (good 19) = true := by decide +kernel

private theorem good_19_209 : (row 209).all (good 19) = true := by decide +kernel

private theorem good_19_213 : (row 213).all (good 19) = true := by decide +kernel

private theorem good_19_223 : (row 223).all (good 19) = true := by decide +kernel

private theorem good_19_239 : (row 239).all (good 19) = true := by decide +kernel

private theorem good_19_245 : (row 245).all (good 19) = true := by decide +kernel

private theorem good_19_all : digits.all (fun a => (row a).all (good 19)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_19_0, good_19_7, good_19_8, good_19_10, good_19_17, good_19_22, good_19_23, good_19_28, good_19_40, good_19_42, good_19_43, good_19_45, good_19_53, good_19_54, good_19_59, good_19_60, good_19_87, good_19_88, good_19_93, good_19_94, good_19_102, good_19_104, good_19_105, good_19_107, good_19_119, good_19_124, good_19_125, good_19_130, good_19_137, good_19_139, good_19_140, good_19_147, good_19_177, good_19_183, good_19_199, good_19_209, good_19_213, good_19_223, good_19_239, good_19_245, Bool.and_true]

private theorem base_good_19 : base.all (good 19) = true := by

  change (digits.flatMap row).all (good 19) = true

  rw [List.all_flatMap]

  exact good_19_all

private theorem good_133_0 : (row 0).all (good 133) = true := by decide +kernel

private theorem good_133_7 : (row 7).all (good 133) = true := by decide +kernel

private theorem good_133_8 : (row 8).all (good 133) = true := by decide +kernel

private theorem good_133_10 : (row 10).all (good 133) = true := by decide +kernel

private theorem good_133_17 : (row 17).all (good 133) = true := by decide +kernel

private theorem good_133_22 : (row 22).all (good 133) = true := by decide +kernel

private theorem good_133_23 : (row 23).all (good 133) = true := by decide +kernel

private theorem good_133_28 : (row 28).all (good 133) = true := by decide +kernel

private theorem good_133_40 : (row 40).all (good 133) = true := by decide +kernel

private theorem good_133_42 : (row 42).all (good 133) = true := by decide +kernel

private theorem good_133_43 : (row 43).all (good 133) = true := by decide +kernel

private theorem good_133_45 : (row 45).all (good 133) = true := by decide +kernel

private theorem good_133_53 : (row 53).all (good 133) = true := by decide +kernel

private theorem good_133_54 : (row 54).all (good 133) = true := by decide +kernel

private theorem good_133_59 : (row 59).all (good 133) = true := by decide +kernel

private theorem good_133_60 : (row 60).all (good 133) = true := by decide +kernel

private theorem good_133_87 : (row 87).all (good 133) = true := by decide +kernel

private theorem good_133_88 : (row 88).all (good 133) = true := by decide +kernel

private theorem good_133_93 : (row 93).all (good 133) = true := by decide +kernel

private theorem good_133_94 : (row 94).all (good 133) = true := by decide +kernel

private theorem good_133_102 : (row 102).all (good 133) = true := by decide +kernel

private theorem good_133_104 : (row 104).all (good 133) = true := by decide +kernel

private theorem good_133_105 : (row 105).all (good 133) = true := by decide +kernel

private theorem good_133_107 : (row 107).all (good 133) = true := by decide +kernel

private theorem good_133_119 : (row 119).all (good 133) = true := by decide +kernel

private theorem good_133_124 : (row 124).all (good 133) = true := by decide +kernel

private theorem good_133_125 : (row 125).all (good 133) = true := by decide +kernel

private theorem good_133_130 : (row 130).all (good 133) = true := by decide +kernel

private theorem good_133_137 : (row 137).all (good 133) = true := by decide +kernel

private theorem good_133_139 : (row 139).all (good 133) = true := by decide +kernel

private theorem good_133_140 : (row 140).all (good 133) = true := by decide +kernel

private theorem good_133_147 : (row 147).all (good 133) = true := by decide +kernel

private theorem good_133_177 : (row 177).all (good 133) = true := by decide +kernel

private theorem good_133_183 : (row 183).all (good 133) = true := by decide +kernel

private theorem good_133_199 : (row 199).all (good 133) = true := by decide +kernel

private theorem good_133_209 : (row 209).all (good 133) = true := by decide +kernel

private theorem good_133_213 : (row 213).all (good 133) = true := by decide +kernel

private theorem good_133_223 : (row 223).all (good 133) = true := by decide +kernel

private theorem good_133_239 : (row 239).all (good 133) = true := by decide +kernel

private theorem good_133_245 : (row 245).all (good 133) = true := by decide +kernel

private theorem good_133_all : digits.all (fun a => (row a).all (good 133)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_133_0, good_133_7, good_133_8, good_133_10, good_133_17, good_133_22, good_133_23, good_133_28, good_133_40, good_133_42, good_133_43, good_133_45, good_133_53, good_133_54, good_133_59, good_133_60, good_133_87, good_133_88, good_133_93, good_133_94, good_133_102, good_133_104, good_133_105, good_133_107, good_133_119, good_133_124, good_133_125, good_133_130, good_133_137, good_133_139, good_133_140, good_133_147, good_133_177, good_133_183, good_133_199, good_133_209, good_133_213, good_133_223, good_133_239, good_133_245, Bool.and_true]

private theorem base_good_133 : base.all (good 133) = true := by

  change (digits.flatMap row).all (good 133) = true

  rw [List.all_flatMap]

  exact good_133_all

private theorem good_163_0 : (row 0).all (good 163) = true := by decide +kernel

private theorem good_163_7 : (row 7).all (good 163) = true := by decide +kernel

private theorem good_163_8 : (row 8).all (good 163) = true := by decide +kernel

private theorem good_163_10 : (row 10).all (good 163) = true := by decide +kernel

private theorem good_163_17 : (row 17).all (good 163) = true := by decide +kernel

private theorem good_163_22 : (row 22).all (good 163) = true := by decide +kernel

private theorem good_163_23 : (row 23).all (good 163) = true := by decide +kernel

private theorem good_163_28 : (row 28).all (good 163) = true := by decide +kernel

private theorem good_163_40 : (row 40).all (good 163) = true := by decide +kernel

private theorem good_163_42 : (row 42).all (good 163) = true := by decide +kernel

private theorem good_163_43 : (row 43).all (good 163) = true := by decide +kernel

private theorem good_163_45 : (row 45).all (good 163) = true := by decide +kernel

private theorem good_163_53 : (row 53).all (good 163) = true := by decide +kernel

private theorem good_163_54 : (row 54).all (good 163) = true := by decide +kernel

private theorem good_163_59 : (row 59).all (good 163) = true := by decide +kernel

private theorem good_163_60 : (row 60).all (good 163) = true := by decide +kernel

private theorem good_163_87 : (row 87).all (good 163) = true := by decide +kernel

private theorem good_163_88 : (row 88).all (good 163) = true := by decide +kernel

private theorem good_163_93 : (row 93).all (good 163) = true := by decide +kernel

private theorem good_163_94 : (row 94).all (good 163) = true := by decide +kernel

private theorem good_163_102 : (row 102).all (good 163) = true := by decide +kernel

private theorem good_163_104 : (row 104).all (good 163) = true := by decide +kernel

private theorem good_163_105 : (row 105).all (good 163) = true := by decide +kernel

private theorem good_163_107 : (row 107).all (good 163) = true := by decide +kernel

private theorem good_163_119 : (row 119).all (good 163) = true := by decide +kernel

private theorem good_163_124 : (row 124).all (good 163) = true := by decide +kernel

private theorem good_163_125 : (row 125).all (good 163) = true := by decide +kernel

private theorem good_163_130 : (row 130).all (good 163) = true := by decide +kernel

private theorem good_163_137 : (row 137).all (good 163) = true := by decide +kernel

private theorem good_163_139 : (row 139).all (good 163) = true := by decide +kernel

private theorem good_163_140 : (row 140).all (good 163) = true := by decide +kernel

private theorem good_163_147 : (row 147).all (good 163) = true := by decide +kernel

private theorem good_163_177 : (row 177).all (good 163) = true := by decide +kernel

private theorem good_163_183 : (row 183).all (good 163) = true := by decide +kernel

private theorem good_163_199 : (row 199).all (good 163) = true := by decide +kernel

private theorem good_163_209 : (row 209).all (good 163) = true := by decide +kernel

private theorem good_163_213 : (row 213).all (good 163) = true := by decide +kernel

private theorem good_163_223 : (row 223).all (good 163) = true := by decide +kernel

private theorem good_163_239 : (row 239).all (good 163) = true := by decide +kernel

private theorem good_163_245 : (row 245).all (good 163) = true := by decide +kernel

private theorem good_163_all : digits.all (fun a => (row a).all (good 163)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_163_0, good_163_7, good_163_8, good_163_10, good_163_17, good_163_22, good_163_23, good_163_28, good_163_40, good_163_42, good_163_43, good_163_45, good_163_53, good_163_54, good_163_59, good_163_60, good_163_87, good_163_88, good_163_93, good_163_94, good_163_102, good_163_104, good_163_105, good_163_107, good_163_119, good_163_124, good_163_125, good_163_130, good_163_137, good_163_139, good_163_140, good_163_147, good_163_177, good_163_183, good_163_199, good_163_209, good_163_213, good_163_223, good_163_239, good_163_245, Bool.and_true]

private theorem base_good_163 : base.all (good 163) = true := by

  change (digits.flatMap row).all (good 163) = true

  rw [List.all_flatMap]

  exact good_163_all

private theorem good_197_0 : (row 0).all (good 197) = true := by decide +kernel

private theorem good_197_7 : (row 7).all (good 197) = true := by decide +kernel

private theorem good_197_8 : (row 8).all (good 197) = true := by decide +kernel

private theorem good_197_10 : (row 10).all (good 197) = true := by decide +kernel

private theorem good_197_17 : (row 17).all (good 197) = true := by decide +kernel

private theorem good_197_22 : (row 22).all (good 197) = true := by decide +kernel

private theorem good_197_23 : (row 23).all (good 197) = true := by decide +kernel

private theorem good_197_28 : (row 28).all (good 197) = true := by decide +kernel

private theorem good_197_40 : (row 40).all (good 197) = true := by decide +kernel

private theorem good_197_42 : (row 42).all (good 197) = true := by decide +kernel

private theorem good_197_43 : (row 43).all (good 197) = true := by decide +kernel

private theorem good_197_45 : (row 45).all (good 197) = true := by decide +kernel

private theorem good_197_53 : (row 53).all (good 197) = true := by decide +kernel

private theorem good_197_54 : (row 54).all (good 197) = true := by decide +kernel

private theorem good_197_59 : (row 59).all (good 197) = true := by decide +kernel

private theorem good_197_60 : (row 60).all (good 197) = true := by decide +kernel

private theorem good_197_87 : (row 87).all (good 197) = true := by decide +kernel

private theorem good_197_88 : (row 88).all (good 197) = true := by decide +kernel

private theorem good_197_93 : (row 93).all (good 197) = true := by decide +kernel

private theorem good_197_94 : (row 94).all (good 197) = true := by decide +kernel

private theorem good_197_102 : (row 102).all (good 197) = true := by decide +kernel

private theorem good_197_104 : (row 104).all (good 197) = true := by decide +kernel

private theorem good_197_105 : (row 105).all (good 197) = true := by decide +kernel

private theorem good_197_107 : (row 107).all (good 197) = true := by decide +kernel

private theorem good_197_119 : (row 119).all (good 197) = true := by decide +kernel

private theorem good_197_124 : (row 124).all (good 197) = true := by decide +kernel

private theorem good_197_125 : (row 125).all (good 197) = true := by decide +kernel

private theorem good_197_130 : (row 130).all (good 197) = true := by decide +kernel

private theorem good_197_137 : (row 137).all (good 197) = true := by decide +kernel

private theorem good_197_139 : (row 139).all (good 197) = true := by decide +kernel

private theorem good_197_140 : (row 140).all (good 197) = true := by decide +kernel

private theorem good_197_147 : (row 147).all (good 197) = true := by decide +kernel

private theorem good_197_177 : (row 177).all (good 197) = true := by decide +kernel

private theorem good_197_183 : (row 183).all (good 197) = true := by decide +kernel

private theorem good_197_199 : (row 199).all (good 197) = true := by decide +kernel

private theorem good_197_209 : (row 209).all (good 197) = true := by decide +kernel

private theorem good_197_213 : (row 213).all (good 197) = true := by decide +kernel

private theorem good_197_223 : (row 223).all (good 197) = true := by decide +kernel

private theorem good_197_239 : (row 239).all (good 197) = true := by decide +kernel

private theorem good_197_245 : (row 245).all (good 197) = true := by decide +kernel

private theorem good_197_all : digits.all (fun a => (row a).all (good 197)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_197_0, good_197_7, good_197_8, good_197_10, good_197_17, good_197_22, good_197_23, good_197_28, good_197_40, good_197_42, good_197_43, good_197_45, good_197_53, good_197_54, good_197_59, good_197_60, good_197_87, good_197_88, good_197_93, good_197_94, good_197_102, good_197_104, good_197_105, good_197_107, good_197_119, good_197_124, good_197_125, good_197_130, good_197_137, good_197_139, good_197_140, good_197_147, good_197_177, good_197_183, good_197_199, good_197_209, good_197_213, good_197_223, good_197_239, good_197_245, Bool.and_true]

private theorem base_good_197 : base.all (good 197) = true := by

  change (digits.flatMap row).all (good 197) = true

  rw [List.all_flatMap]

  exact good_197_all

private theorem free0 : ThreeAPFree {a | a ∈ base} := shiftedRows_free (by decide : 275 ≠ 0) digits shifts digits_verified

private theorem free1 : ThreeAPFree {a | a ∈ (19 :: base)} := by

  refine insertionCheck_sound (base) member 19 ?_ free0 ?_

  · exact base_covered

  · change (base).all (good 19) = true

    exact base_good_19

private theorem free2 : ThreeAPFree {a | a ∈ (133 :: 19 :: base)} := by

  refine insertionCheck_sound (19 :: base) member 133 ?_ free1 ?_

  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel

  · change (19 :: base).all (good 133) = true

    simp only [List.all_cons, base_good_133, Bool.and_true]
    decide +kernel

private theorem free3 : ThreeAPFree {a | a ∈ (163 :: 133 :: 19 :: base)} := by

  refine insertionCheck_sound (133 :: 19 :: base) member 163 ?_ free2 ?_

  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel

  · change (133 :: 19 :: base).all (good 163) = true

    simp only [List.all_cons, base_good_163, Bool.and_true]
    decide +kernel

private theorem free4 : ThreeAPFree {a | a ∈ (197 :: 163 :: 133 :: 19 :: base)} := by

  refine insertionCheck_sound (163 :: 133 :: 19 :: base) member 197 ?_ free3 ?_

  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel

  · change (163 :: 133 :: 19 :: base).all (good 197) = true

    simp only [List.all_cons, base_good_197, Bool.and_true]
    decide +kernel

theorem free : ThreeAPFree {x | x ∈ points} := free4

theorem count_digit_lt {a : ℕ} (ha : a ∈ digits) : a < 275 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show digits.all (fun i => decide (i < 275)) = true by decide) a ha)

def countEncode (a b : ℕ) : ZMod 75625 :=
  ((a + 275 * ((b + shifts a) % 275) : ℕ) : ZMod 75625)

theorem count_encode_val (a b : ℕ) (ha : a < 275) :
    (countEncode a b).val = a + 275 * ((b + shifts a) % 275) := by
  apply ZMod.val_natCast_of_lt
  have bound := Nat.mod_lt (b + shifts a) (by decide : 0 < 275)
  omega

theorem count_encode_low (a b : ℕ) (ha : a < 275) :
    (countEncode a b).val % 275 = a := by
  rw [count_encode_val a b ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem count_base_nodup : base.Nodup := by
  have distinct : digits.Nodup := by decide
  change (digits.flatMap fun a => digits.map (countEncode a)).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    apply distinct.map_on
    intro b hb c hc he
    have hv := congrArg ZMod.val he
    rw [count_encode_val a b (count_digit_lt ha), count_encode_val a c (count_digit_lt ha)] at hv
    have hh : b + shifts a ≡ c + shifts a [MOD 275] := by
      change (b + shifts a) % 275 = (c + shifts a) % 275
      omega
    exact (Nat.ModEq.add_right_cancel' (shifts a) hh).eq_of_lt_of_lt
      (count_digit_lt hb) (count_digit_lt hc)
  · apply List.Pairwise.imp_of_mem _ distinct
    intro a c ha hc hac z hz₁ hz₂
    obtain ⟨b, _, he⟩ := List.mem_map.mp hz₁
    obtain ⟨d, _, hf⟩ := List.mem_map.mp hz₂
    have eq := congrArg (fun x : ZMod 75625 => x.val % 275) (he.trans hf.symm)
    exact hac ((count_encode_low a b (count_digit_lt ha)).symm.trans
      (eq.trans (count_encode_low c d (count_digit_lt hc))))

theorem points_nodup : points.Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨by decide, count_base_nodup, ?_⟩
  intro z he hb
  have absent : extras.all (fun x => decide (x.val % 275 ∉ digits)) = true := by decide
  have hno := of_decide_eq_true (List.all_eq_true.mp absent z (List.mem_reverse.mp he))
  change z ∈ digits.flatMap (fun a => digits.map (countEncode a)) at hb
  obtain ⟨a, ha, row⟩ := List.mem_flatMap.mp hb
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp row
  exact hno ((count_encode_low a b (count_digit_lt ha)).symm ▸ ha)

theorem cardinality : points.toFinset.card = 1604 := by
  rw [List.toFinset_card_of_nodup points_nodup, points, List.length_append,
    List.length_reverse, base, shiftedRows, List.length_flatMap]
  simp only [List.length_map]
  rfl

theorem certificate : ∃ s : Finset (ZMod 75625), s.card = 1604 ∧ ThreeAPFree (s : Set (ZMod 75625)) := by
  refine ⟨points.toFinset, cardinality, ?_⟩
  apply ThreeAPFree.mono _ free
  intro a ha
  exact List.mem_toFinset.mp ha

end ExplicitCyclic1604
