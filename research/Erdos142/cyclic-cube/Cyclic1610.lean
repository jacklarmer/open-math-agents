import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A 1,610-point three-term-progression-free subset of the cyclic group of order 75,625

The 40-digit alphabet is Gavin Theobald's cyclic set, recorded in J. Wróblewski's
non-averaging sets database (https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT).
The construction draws on Left to Solve notes #183555 and #186377.

The base has 40 low digits. For each low digit, the high digits are a translate of
one 40-point alphabet modulo 275. The additional 10 residues are listed in `extras` below.
The finite certificate checks the possible modular completions for each extra point.
`ExplicitCyclic1610.certificate` gives the cardinality and Mathlib's `ThreeAPFree` property.
-/

namespace CyclicAPCertificate1610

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

end CyclicAPCertificate1610

namespace ExplicitCyclic1610
open CyclicAPCertificate1610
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
            if a = 0 then 172 else 0
          else
            if a = 7 then 270 else 0
        else
          if a < 10 then
            if a = 8 then 151 else 0
          else
            if a < 17 then
              if a = 10 then 131 else 0
            else
              if a = 17 then 229 else 0
      else
        if a < 28 then
          if a < 23 then
            if a = 22 then 71 else 0
          else
            if a = 23 then 171 else 0
        else
          if a < 40 then
            if a = 28 then 179 else 0
          else
            if a < 42 then
              if a = 40 then 63 else 0
            else
              if a = 42 then 99 else 0
    else
      if a < 60 then
        if a < 53 then
          if a < 45 then
            if a = 43 then 144 else 0
          else
            if a = 45 then 126 else 0
        else
          if a < 54 then
            if a = 53 then 268 else 0
          else
            if a < 59 then
              if a = 54 then 94 else 0
            else
              if a = 59 then 100 else 0
      else
        if a < 88 then
          if a < 87 then
            if a = 60 then 36 else 0
          else
            if a = 87 then 162 else 0
        else
          if a < 93 then
            if a = 88 then 98 else 0
          else
            if a < 94 then
              if a = 93 then 104 else 0
            else
              if a = 94 then 205 else 0
  else
    if a < 140 then
      if a < 124 then
        if a < 105 then
          if a < 104 then
            if a = 102 then 72 else 0
          else
            if a = 104 then 54 else 0
        else
          if a < 107 then
            if a = 105 then 99 else 0
          else
            if a < 119 then
              if a = 107 then 135 else 0
            else
              if a = 119 then 19 else 0
      else
        if a < 130 then
          if a < 125 then
            if a = 124 then 27 else 0
          else
            if a = 125 then 127 else 0
        else
          if a < 137 then
            if a = 130 then 244 else 0
          else
            if a < 139 then
              if a = 137 then 67 else 0
            else
              if a = 139 then 47 else 0
    else
      if a < 209 then
        if a < 177 then
          if a < 147 then
            if a = 140 then 203 else 0
          else
            if a = 147 then 26 else 0
        else
          if a < 183 then
            if a = 177 then 232 else 0
          else
            if a < 199 then
              if a = 183 then 10 else 0
            else
              if a = 199 then 131 else 0
      else
        if a < 223 then
          if a < 213 then
            if a = 209 then 200 else 0
          else
            if a = 213 then 272 else 0
        else
          if a < 239 then
            if a = 223 then 66 else 0
          else
            if a < 245 then
              if a = 239 then 187 else 0
            else
              if a = 245 then 240 else 0

def extras : List (ZMod 75625) := [2136, 53868, 56720, 41154, 12227, 38302, 56594, 38428, 7170, 17261]

def base : List (ZMod 75625) := shiftedRows 275 digits shifts

def points : List (ZMod 75625) := extras.reverse ++ base

/-- One bit per high digit, indexed by low digit, for the proposed final set. -/
def mask (a : ℕ) : ℕ :=
  if a < 104 then
    if a < 45 then
      if a < 22 then
        if a < 10 then
          if a < 7 then
            if a = 0 then 30534837100247744673370055154405556115571460422833028875537078289250054153646964758 else 0
          else
            if a < 8 then
              if a = 7 then 1897137591858643017671612534178623095731207415879777106673435765231092763789234220 else 0
            else
              if a = 8 then 1897789006699942862379068606038409374050179210920835932957386004092817651200532547 else 0
        else
          if a < 17 then
            if a = 10 then 6169578012570696514325207928032578184534155416358944573101602210264175782039388168 else 0
          else
            if a < 20 then
              if a = 17 then 42685838330424865132875277179162919701875211303139218760340044547180252132334920064 else 0
            else
              if a = 20 then 67108864 else 0
      else
        if a < 40 then
          if a < 23 then
            if a = 22 then 1897166990399346884735453866319861792457934398757255537883199800181003391376818720 else 0
          else
            if a < 28 then
              if a = 23 then 15267418550123872336685027577202778057785730211416514437768539144625027076823482379 else 0
            else
              if a = 28 then 23121364380253176352443246116873369508333256018348653565121201546198361256394492736 else 0
        else
          if a < 42 then
            if a = 40 then 7595961168813001632047645940194682689198690521292565534334748474762051908580411394 else 0
          else
            if a < 43 then
              if a = 42 then 114514678965556194131306997647954222011644361815274186638662289978235551874 else 0
            else
              if a = 43 then 31791881110190001446093769031388915001223355456846390301202653272616591131246920512 else 0
    else
      if a < 77 then
        if a < 59 then
          if a < 53 then
            if a = 45 then 15369900033406342632630958894809759526410495786856057027689209520155945221354422272 else 0
          else
            if a < 54 then
              if a = 53 then 474284397964660754417903133544655773932801853969944276668358941307773190947308555 else 0
            else
              if a = 54 then 3794275183706960809313205103368029041034520295387596309172264445229493993861283844 else 0
        else
          if a < 60 then
            if a = 59 then 229029357931112388262613995295908444023288723630548373277324579956471103748 else 0
          else
            if a < 70 then
              if a = 60 then 927297933916595441158190936236246486302229663858555113119844848270515485278273 else 0
            else
              if a = 70 then 102844034832575377634685573909834406561420991602098741459288064 else 0
      else
        if a < 93 then
          if a < 87 then
            if a = 77 then 696898287454081973172991196020261297061888 else 0
          else
            if a < 88 then
              if a = 87 then 1334101270024840313408691519624584769953345861592948193101716904281979248273659968 else 0
            else
              if a = 88 then 57257339482778097065653498823977111005822180907637093319331144989117775937 else 0
        else
          if a < 94 then
            if a = 93 then 3664469726897798212201823924734535104372619578088773972437193279303537659968 else 0
          else
            if a < 102 then
              if a = 94 then 90320373879337257157702038443060154324816418270586250173757911899143011731636224 else 0
            else
              if a = 102 then 3794333980798693769470907732639723584915868797514511075766399600362006782753637440 else 0
  else
    if a < 177 then
      if a < 127 then
        if a < 119 then
          if a < 105 then
            if a = 104 then 251978060415861462040066435774735574910838121019631417212056687662975722136535044 else 0
          else
            if a < 107 then
              if a = 105 then 114514678965556194131306997647954222011644361815274186638662289978235551874 else 0
            else
              if a = 107 then 38004845319077110762970142260286285119971272941363753130506497559886053599967445121 else 0
        else
          if a < 124 then
            if a = 119 then 30105950276423996672825608493241951105986596634325578774245125405326824949940224 else 0
          else
            if a < 125 then
              if a = 124 then 7707123270764543148243355774269939483132568738387348166206752103763667187184697344 else 0
            else
              if a = 125 then 30739800066812685265261917789619519052820991573712114055378419040311890442708844544 else 0
      else
        if a < 139 then
          if a < 130 then
            if a = 127 then 17592186044416 else 0
          else
            if a < 137 then
              if a = 130 then 7948008837049612044509693876940008513999863725465037517644709991416524600541993472 else 0
            else
              if a = 137 then 118572936899959180295965866644991362028620899922328471117699987511312711961051170 else 0
        else
          if a < 140 then
            if a = 139 then 1899106168661187463491975037411832803946966351582320871669442249258015713849903104 else 0
          else
            if a < 147 then
              if a = 140 then 22580093469834314289425509610765038581204104567646562543439477974785752932909056 else 0
            else
              if a = 147 then 3853561635382271574121677887134969741566284369193674083103376051881833593592348672 else 0
    else
      if a < 211 then
        if a < 199 then
          if a < 179 then
            if a = 177 then 37944692233128753731836294492128528452125621823216949887124667355738222495365532677 else 0
          else
            if a < 183 then
              if a = 179 then 713623846352979940529142984724747568191373312 else 0
            else
              if a = 183 then 58800684133640618501612516588363185753880071551417146043447510557278954980352 else 0
        else
          if a < 203 then
            if a = 199 then 6169578012570696514325207928032578184534155416358944573101602210264175782039388168 else 0
          else
            if a < 209 then
              if a = 203 then 696898287454081973172991196020261297061888 else 0
            else
              if a = 209 then 2822511683729289286178188701345629822650513070955820317929934746848219116613632 else 0
      else
        if a < 223 then
          if a < 213 then
            if a = 211 then 4611686018427388032 else 0
          else
            if a < 219 then
              if a = 213 then 7588550367434572070686450136714492382924829663519108426693743060924371055156936880 else 0
            else
              if a = 219 then 51422017416287688817342786954917203280710495801049370729644032 else 0
        else
          if a < 243 then
            if a < 239 then
              if a = 223 then 59286468449979590147982933322495681014310449961164235558849993755656355980525585 else 0
            else
              if a = 239 then 30354201785571900000852100860790908373517809820457388876471228805726867108701880417 else 0
          else
            if a < 245 then
              if a = 243 then 50216813883093446110686315385661331328818843555712276103168 else 0
            else
              if a = 245 then 496750552315600752781855867308750532124991482841564844852794374463532787533874592 else 0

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

private theorem good_2136_0 : (row 0).all (good 2136) = true := by decide +kernel

private theorem good_2136_7 : (row 7).all (good 2136) = true := by decide +kernel

private theorem good_2136_8 : (row 8).all (good 2136) = true := by decide +kernel

private theorem good_2136_10 : (row 10).all (good 2136) = true := by decide +kernel

private theorem good_2136_17 : (row 17).all (good 2136) = true := by decide +kernel

private theorem good_2136_22 : (row 22).all (good 2136) = true := by decide +kernel

private theorem good_2136_23 : (row 23).all (good 2136) = true := by decide +kernel

private theorem good_2136_28 : (row 28).all (good 2136) = true := by decide +kernel

private theorem good_2136_40 : (row 40).all (good 2136) = true := by decide +kernel

private theorem good_2136_42 : (row 42).all (good 2136) = true := by decide +kernel

private theorem good_2136_43 : (row 43).all (good 2136) = true := by decide +kernel

private theorem good_2136_45 : (row 45).all (good 2136) = true := by decide +kernel

private theorem good_2136_53 : (row 53).all (good 2136) = true := by decide +kernel

private theorem good_2136_54 : (row 54).all (good 2136) = true := by decide +kernel

private theorem good_2136_59 : (row 59).all (good 2136) = true := by decide +kernel

private theorem good_2136_60 : (row 60).all (good 2136) = true := by decide +kernel

private theorem good_2136_87 : (row 87).all (good 2136) = true := by decide +kernel

private theorem good_2136_88 : (row 88).all (good 2136) = true := by decide +kernel

private theorem good_2136_93 : (row 93).all (good 2136) = true := by decide +kernel

private theorem good_2136_94 : (row 94).all (good 2136) = true := by decide +kernel

private theorem good_2136_102 : (row 102).all (good 2136) = true := by decide +kernel

private theorem good_2136_104 : (row 104).all (good 2136) = true := by decide +kernel

private theorem good_2136_105 : (row 105).all (good 2136) = true := by decide +kernel

private theorem good_2136_107 : (row 107).all (good 2136) = true := by decide +kernel

private theorem good_2136_119 : (row 119).all (good 2136) = true := by decide +kernel

private theorem good_2136_124 : (row 124).all (good 2136) = true := by decide +kernel

private theorem good_2136_125 : (row 125).all (good 2136) = true := by decide +kernel

private theorem good_2136_130 : (row 130).all (good 2136) = true := by decide +kernel

private theorem good_2136_137 : (row 137).all (good 2136) = true := by decide +kernel

private theorem good_2136_139 : (row 139).all (good 2136) = true := by decide +kernel

private theorem good_2136_140 : (row 140).all (good 2136) = true := by decide +kernel

private theorem good_2136_147 : (row 147).all (good 2136) = true := by decide +kernel

private theorem good_2136_177 : (row 177).all (good 2136) = true := by decide +kernel

private theorem good_2136_183 : (row 183).all (good 2136) = true := by decide +kernel

private theorem good_2136_199 : (row 199).all (good 2136) = true := by decide +kernel

private theorem good_2136_209 : (row 209).all (good 2136) = true := by decide +kernel

private theorem good_2136_213 : (row 213).all (good 2136) = true := by decide +kernel

private theorem good_2136_223 : (row 223).all (good 2136) = true := by decide +kernel

private theorem good_2136_239 : (row 239).all (good 2136) = true := by decide +kernel

private theorem good_2136_245 : (row 245).all (good 2136) = true := by decide +kernel

private theorem good_2136_all : digits.all (fun a => (row a).all (good 2136)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_2136_0, good_2136_7, good_2136_8, good_2136_10, good_2136_17, good_2136_22, good_2136_23, good_2136_28, good_2136_40, good_2136_42, good_2136_43, good_2136_45, good_2136_53, good_2136_54, good_2136_59, good_2136_60, good_2136_87, good_2136_88, good_2136_93, good_2136_94, good_2136_102, good_2136_104, good_2136_105, good_2136_107, good_2136_119, good_2136_124, good_2136_125, good_2136_130, good_2136_137, good_2136_139, good_2136_140, good_2136_147, good_2136_177, good_2136_183, good_2136_199, good_2136_209, good_2136_213, good_2136_223, good_2136_239, good_2136_245, Bool.and_true]

private theorem base_good_2136 : base.all (good 2136) = true := by

  change (digits.flatMap row).all (good 2136) = true

  rw [List.all_flatMap]

  exact good_2136_all

private theorem good_53868_0 : (row 0).all (good 53868) = true := by decide +kernel

private theorem good_53868_7 : (row 7).all (good 53868) = true := by decide +kernel

private theorem good_53868_8 : (row 8).all (good 53868) = true := by decide +kernel

private theorem good_53868_10 : (row 10).all (good 53868) = true := by decide +kernel

private theorem good_53868_17 : (row 17).all (good 53868) = true := by decide +kernel

private theorem good_53868_22 : (row 22).all (good 53868) = true := by decide +kernel

private theorem good_53868_23 : (row 23).all (good 53868) = true := by decide +kernel

private theorem good_53868_28 : (row 28).all (good 53868) = true := by decide +kernel

private theorem good_53868_40 : (row 40).all (good 53868) = true := by decide +kernel

private theorem good_53868_42 : (row 42).all (good 53868) = true := by decide +kernel

private theorem good_53868_43 : (row 43).all (good 53868) = true := by decide +kernel

private theorem good_53868_45 : (row 45).all (good 53868) = true := by decide +kernel

private theorem good_53868_53 : (row 53).all (good 53868) = true := by decide +kernel

private theorem good_53868_54 : (row 54).all (good 53868) = true := by decide +kernel

private theorem good_53868_59 : (row 59).all (good 53868) = true := by decide +kernel

private theorem good_53868_60 : (row 60).all (good 53868) = true := by decide +kernel

private theorem good_53868_87 : (row 87).all (good 53868) = true := by decide +kernel

private theorem good_53868_88 : (row 88).all (good 53868) = true := by decide +kernel

private theorem good_53868_93 : (row 93).all (good 53868) = true := by decide +kernel

private theorem good_53868_94 : (row 94).all (good 53868) = true := by decide +kernel

private theorem good_53868_102 : (row 102).all (good 53868) = true := by decide +kernel

private theorem good_53868_104 : (row 104).all (good 53868) = true := by decide +kernel

private theorem good_53868_105 : (row 105).all (good 53868) = true := by decide +kernel

private theorem good_53868_107 : (row 107).all (good 53868) = true := by decide +kernel

private theorem good_53868_119 : (row 119).all (good 53868) = true := by decide +kernel

private theorem good_53868_124 : (row 124).all (good 53868) = true := by decide +kernel

private theorem good_53868_125 : (row 125).all (good 53868) = true := by decide +kernel

private theorem good_53868_130 : (row 130).all (good 53868) = true := by decide +kernel

private theorem good_53868_137 : (row 137).all (good 53868) = true := by decide +kernel

private theorem good_53868_139 : (row 139).all (good 53868) = true := by decide +kernel

private theorem good_53868_140 : (row 140).all (good 53868) = true := by decide +kernel

private theorem good_53868_147 : (row 147).all (good 53868) = true := by decide +kernel

private theorem good_53868_177 : (row 177).all (good 53868) = true := by decide +kernel

private theorem good_53868_183 : (row 183).all (good 53868) = true := by decide +kernel

private theorem good_53868_199 : (row 199).all (good 53868) = true := by decide +kernel

private theorem good_53868_209 : (row 209).all (good 53868) = true := by decide +kernel

private theorem good_53868_213 : (row 213).all (good 53868) = true := by decide +kernel

private theorem good_53868_223 : (row 223).all (good 53868) = true := by decide +kernel

private theorem good_53868_239 : (row 239).all (good 53868) = true := by decide +kernel

private theorem good_53868_245 : (row 245).all (good 53868) = true := by decide +kernel

private theorem good_53868_all : digits.all (fun a => (row a).all (good 53868)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_53868_0, good_53868_7, good_53868_8, good_53868_10, good_53868_17, good_53868_22, good_53868_23, good_53868_28, good_53868_40, good_53868_42, good_53868_43, good_53868_45, good_53868_53, good_53868_54, good_53868_59, good_53868_60, good_53868_87, good_53868_88, good_53868_93, good_53868_94, good_53868_102, good_53868_104, good_53868_105, good_53868_107, good_53868_119, good_53868_124, good_53868_125, good_53868_130, good_53868_137, good_53868_139, good_53868_140, good_53868_147, good_53868_177, good_53868_183, good_53868_199, good_53868_209, good_53868_213, good_53868_223, good_53868_239, good_53868_245, Bool.and_true]

private theorem base_good_53868 : base.all (good 53868) = true := by

  change (digits.flatMap row).all (good 53868) = true

  rw [List.all_flatMap]

  exact good_53868_all

private theorem good_56720_0 : (row 0).all (good 56720) = true := by decide +kernel

private theorem good_56720_7 : (row 7).all (good 56720) = true := by decide +kernel

private theorem good_56720_8 : (row 8).all (good 56720) = true := by decide +kernel

private theorem good_56720_10 : (row 10).all (good 56720) = true := by decide +kernel

private theorem good_56720_17 : (row 17).all (good 56720) = true := by decide +kernel

private theorem good_56720_22 : (row 22).all (good 56720) = true := by decide +kernel

private theorem good_56720_23 : (row 23).all (good 56720) = true := by decide +kernel

private theorem good_56720_28 : (row 28).all (good 56720) = true := by decide +kernel

private theorem good_56720_40 : (row 40).all (good 56720) = true := by decide +kernel

private theorem good_56720_42 : (row 42).all (good 56720) = true := by decide +kernel

private theorem good_56720_43 : (row 43).all (good 56720) = true := by decide +kernel

private theorem good_56720_45 : (row 45).all (good 56720) = true := by decide +kernel

private theorem good_56720_53 : (row 53).all (good 56720) = true := by decide +kernel

private theorem good_56720_54 : (row 54).all (good 56720) = true := by decide +kernel

private theorem good_56720_59 : (row 59).all (good 56720) = true := by decide +kernel

private theorem good_56720_60 : (row 60).all (good 56720) = true := by decide +kernel

private theorem good_56720_87 : (row 87).all (good 56720) = true := by decide +kernel

private theorem good_56720_88 : (row 88).all (good 56720) = true := by decide +kernel

private theorem good_56720_93 : (row 93).all (good 56720) = true := by decide +kernel

private theorem good_56720_94 : (row 94).all (good 56720) = true := by decide +kernel

private theorem good_56720_102 : (row 102).all (good 56720) = true := by decide +kernel

private theorem good_56720_104 : (row 104).all (good 56720) = true := by decide +kernel

private theorem good_56720_105 : (row 105).all (good 56720) = true := by decide +kernel

private theorem good_56720_107 : (row 107).all (good 56720) = true := by decide +kernel

private theorem good_56720_119 : (row 119).all (good 56720) = true := by decide +kernel

private theorem good_56720_124 : (row 124).all (good 56720) = true := by decide +kernel

private theorem good_56720_125 : (row 125).all (good 56720) = true := by decide +kernel

private theorem good_56720_130 : (row 130).all (good 56720) = true := by decide +kernel

private theorem good_56720_137 : (row 137).all (good 56720) = true := by decide +kernel

private theorem good_56720_139 : (row 139).all (good 56720) = true := by decide +kernel

private theorem good_56720_140 : (row 140).all (good 56720) = true := by decide +kernel

private theorem good_56720_147 : (row 147).all (good 56720) = true := by decide +kernel

private theorem good_56720_177 : (row 177).all (good 56720) = true := by decide +kernel

private theorem good_56720_183 : (row 183).all (good 56720) = true := by decide +kernel

private theorem good_56720_199 : (row 199).all (good 56720) = true := by decide +kernel

private theorem good_56720_209 : (row 209).all (good 56720) = true := by decide +kernel

private theorem good_56720_213 : (row 213).all (good 56720) = true := by decide +kernel

private theorem good_56720_223 : (row 223).all (good 56720) = true := by decide +kernel

private theorem good_56720_239 : (row 239).all (good 56720) = true := by decide +kernel

private theorem good_56720_245 : (row 245).all (good 56720) = true := by decide +kernel

private theorem good_56720_all : digits.all (fun a => (row a).all (good 56720)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_56720_0, good_56720_7, good_56720_8, good_56720_10, good_56720_17, good_56720_22, good_56720_23, good_56720_28, good_56720_40, good_56720_42, good_56720_43, good_56720_45, good_56720_53, good_56720_54, good_56720_59, good_56720_60, good_56720_87, good_56720_88, good_56720_93, good_56720_94, good_56720_102, good_56720_104, good_56720_105, good_56720_107, good_56720_119, good_56720_124, good_56720_125, good_56720_130, good_56720_137, good_56720_139, good_56720_140, good_56720_147, good_56720_177, good_56720_183, good_56720_199, good_56720_209, good_56720_213, good_56720_223, good_56720_239, good_56720_245, Bool.and_true]

private theorem base_good_56720 : base.all (good 56720) = true := by

  change (digits.flatMap row).all (good 56720) = true

  rw [List.all_flatMap]

  exact good_56720_all

private theorem good_41154_0 : (row 0).all (good 41154) = true := by decide +kernel

private theorem good_41154_7 : (row 7).all (good 41154) = true := by decide +kernel

private theorem good_41154_8 : (row 8).all (good 41154) = true := by decide +kernel

private theorem good_41154_10 : (row 10).all (good 41154) = true := by decide +kernel

private theorem good_41154_17 : (row 17).all (good 41154) = true := by decide +kernel

private theorem good_41154_22 : (row 22).all (good 41154) = true := by decide +kernel

private theorem good_41154_23 : (row 23).all (good 41154) = true := by decide +kernel

private theorem good_41154_28 : (row 28).all (good 41154) = true := by decide +kernel

private theorem good_41154_40 : (row 40).all (good 41154) = true := by decide +kernel

private theorem good_41154_42 : (row 42).all (good 41154) = true := by decide +kernel

private theorem good_41154_43 : (row 43).all (good 41154) = true := by decide +kernel

private theorem good_41154_45 : (row 45).all (good 41154) = true := by decide +kernel

private theorem good_41154_53 : (row 53).all (good 41154) = true := by decide +kernel

private theorem good_41154_54 : (row 54).all (good 41154) = true := by decide +kernel

private theorem good_41154_59 : (row 59).all (good 41154) = true := by decide +kernel

private theorem good_41154_60 : (row 60).all (good 41154) = true := by decide +kernel

private theorem good_41154_87 : (row 87).all (good 41154) = true := by decide +kernel

private theorem good_41154_88 : (row 88).all (good 41154) = true := by decide +kernel

private theorem good_41154_93 : (row 93).all (good 41154) = true := by decide +kernel

private theorem good_41154_94 : (row 94).all (good 41154) = true := by decide +kernel

private theorem good_41154_102 : (row 102).all (good 41154) = true := by decide +kernel

private theorem good_41154_104 : (row 104).all (good 41154) = true := by decide +kernel

private theorem good_41154_105 : (row 105).all (good 41154) = true := by decide +kernel

private theorem good_41154_107 : (row 107).all (good 41154) = true := by decide +kernel

private theorem good_41154_119 : (row 119).all (good 41154) = true := by decide +kernel

private theorem good_41154_124 : (row 124).all (good 41154) = true := by decide +kernel

private theorem good_41154_125 : (row 125).all (good 41154) = true := by decide +kernel

private theorem good_41154_130 : (row 130).all (good 41154) = true := by decide +kernel

private theorem good_41154_137 : (row 137).all (good 41154) = true := by decide +kernel

private theorem good_41154_139 : (row 139).all (good 41154) = true := by decide +kernel

private theorem good_41154_140 : (row 140).all (good 41154) = true := by decide +kernel

private theorem good_41154_147 : (row 147).all (good 41154) = true := by decide +kernel

private theorem good_41154_177 : (row 177).all (good 41154) = true := by decide +kernel

private theorem good_41154_183 : (row 183).all (good 41154) = true := by decide +kernel

private theorem good_41154_199 : (row 199).all (good 41154) = true := by decide +kernel

private theorem good_41154_209 : (row 209).all (good 41154) = true := by decide +kernel

private theorem good_41154_213 : (row 213).all (good 41154) = true := by decide +kernel

private theorem good_41154_223 : (row 223).all (good 41154) = true := by decide +kernel

private theorem good_41154_239 : (row 239).all (good 41154) = true := by decide +kernel

private theorem good_41154_245 : (row 245).all (good 41154) = true := by decide +kernel

private theorem good_41154_all : digits.all (fun a => (row a).all (good 41154)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_41154_0, good_41154_7, good_41154_8, good_41154_10, good_41154_17, good_41154_22, good_41154_23, good_41154_28, good_41154_40, good_41154_42, good_41154_43, good_41154_45, good_41154_53, good_41154_54, good_41154_59, good_41154_60, good_41154_87, good_41154_88, good_41154_93, good_41154_94, good_41154_102, good_41154_104, good_41154_105, good_41154_107, good_41154_119, good_41154_124, good_41154_125, good_41154_130, good_41154_137, good_41154_139, good_41154_140, good_41154_147, good_41154_177, good_41154_183, good_41154_199, good_41154_209, good_41154_213, good_41154_223, good_41154_239, good_41154_245, Bool.and_true]

private theorem base_good_41154 : base.all (good 41154) = true := by

  change (digits.flatMap row).all (good 41154) = true

  rw [List.all_flatMap]

  exact good_41154_all

private theorem good_12227_0 : (row 0).all (good 12227) = true := by decide +kernel

private theorem good_12227_7 : (row 7).all (good 12227) = true := by decide +kernel

private theorem good_12227_8 : (row 8).all (good 12227) = true := by decide +kernel

private theorem good_12227_10 : (row 10).all (good 12227) = true := by decide +kernel

private theorem good_12227_17 : (row 17).all (good 12227) = true := by decide +kernel

private theorem good_12227_22 : (row 22).all (good 12227) = true := by decide +kernel

private theorem good_12227_23 : (row 23).all (good 12227) = true := by decide +kernel

private theorem good_12227_28 : (row 28).all (good 12227) = true := by decide +kernel

private theorem good_12227_40 : (row 40).all (good 12227) = true := by decide +kernel

private theorem good_12227_42 : (row 42).all (good 12227) = true := by decide +kernel

private theorem good_12227_43 : (row 43).all (good 12227) = true := by decide +kernel

private theorem good_12227_45 : (row 45).all (good 12227) = true := by decide +kernel

private theorem good_12227_53 : (row 53).all (good 12227) = true := by decide +kernel

private theorem good_12227_54 : (row 54).all (good 12227) = true := by decide +kernel

private theorem good_12227_59 : (row 59).all (good 12227) = true := by decide +kernel

private theorem good_12227_60 : (row 60).all (good 12227) = true := by decide +kernel

private theorem good_12227_87 : (row 87).all (good 12227) = true := by decide +kernel

private theorem good_12227_88 : (row 88).all (good 12227) = true := by decide +kernel

private theorem good_12227_93 : (row 93).all (good 12227) = true := by decide +kernel

private theorem good_12227_94 : (row 94).all (good 12227) = true := by decide +kernel

private theorem good_12227_102 : (row 102).all (good 12227) = true := by decide +kernel

private theorem good_12227_104 : (row 104).all (good 12227) = true := by decide +kernel

private theorem good_12227_105 : (row 105).all (good 12227) = true := by decide +kernel

private theorem good_12227_107 : (row 107).all (good 12227) = true := by decide +kernel

private theorem good_12227_119 : (row 119).all (good 12227) = true := by decide +kernel

private theorem good_12227_124 : (row 124).all (good 12227) = true := by decide +kernel

private theorem good_12227_125 : (row 125).all (good 12227) = true := by decide +kernel

private theorem good_12227_130 : (row 130).all (good 12227) = true := by decide +kernel

private theorem good_12227_137 : (row 137).all (good 12227) = true := by decide +kernel

private theorem good_12227_139 : (row 139).all (good 12227) = true := by decide +kernel

private theorem good_12227_140 : (row 140).all (good 12227) = true := by decide +kernel

private theorem good_12227_147 : (row 147).all (good 12227) = true := by decide +kernel

private theorem good_12227_177 : (row 177).all (good 12227) = true := by decide +kernel

private theorem good_12227_183 : (row 183).all (good 12227) = true := by decide +kernel

private theorem good_12227_199 : (row 199).all (good 12227) = true := by decide +kernel

private theorem good_12227_209 : (row 209).all (good 12227) = true := by decide +kernel

private theorem good_12227_213 : (row 213).all (good 12227) = true := by decide +kernel

private theorem good_12227_223 : (row 223).all (good 12227) = true := by decide +kernel

private theorem good_12227_239 : (row 239).all (good 12227) = true := by decide +kernel

private theorem good_12227_245 : (row 245).all (good 12227) = true := by decide +kernel

private theorem good_12227_all : digits.all (fun a => (row a).all (good 12227)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_12227_0, good_12227_7, good_12227_8, good_12227_10, good_12227_17, good_12227_22, good_12227_23, good_12227_28, good_12227_40, good_12227_42, good_12227_43, good_12227_45, good_12227_53, good_12227_54, good_12227_59, good_12227_60, good_12227_87, good_12227_88, good_12227_93, good_12227_94, good_12227_102, good_12227_104, good_12227_105, good_12227_107, good_12227_119, good_12227_124, good_12227_125, good_12227_130, good_12227_137, good_12227_139, good_12227_140, good_12227_147, good_12227_177, good_12227_183, good_12227_199, good_12227_209, good_12227_213, good_12227_223, good_12227_239, good_12227_245, Bool.and_true]

private theorem base_good_12227 : base.all (good 12227) = true := by

  change (digits.flatMap row).all (good 12227) = true

  rw [List.all_flatMap]

  exact good_12227_all

private theorem good_38302_0 : (row 0).all (good 38302) = true := by decide +kernel

private theorem good_38302_7 : (row 7).all (good 38302) = true := by decide +kernel

private theorem good_38302_8 : (row 8).all (good 38302) = true := by decide +kernel

private theorem good_38302_10 : (row 10).all (good 38302) = true := by decide +kernel

private theorem good_38302_17 : (row 17).all (good 38302) = true := by decide +kernel

private theorem good_38302_22 : (row 22).all (good 38302) = true := by decide +kernel

private theorem good_38302_23 : (row 23).all (good 38302) = true := by decide +kernel

private theorem good_38302_28 : (row 28).all (good 38302) = true := by decide +kernel

private theorem good_38302_40 : (row 40).all (good 38302) = true := by decide +kernel

private theorem good_38302_42 : (row 42).all (good 38302) = true := by decide +kernel

private theorem good_38302_43 : (row 43).all (good 38302) = true := by decide +kernel

private theorem good_38302_45 : (row 45).all (good 38302) = true := by decide +kernel

private theorem good_38302_53 : (row 53).all (good 38302) = true := by decide +kernel

private theorem good_38302_54 : (row 54).all (good 38302) = true := by decide +kernel

private theorem good_38302_59 : (row 59).all (good 38302) = true := by decide +kernel

private theorem good_38302_60 : (row 60).all (good 38302) = true := by decide +kernel

private theorem good_38302_87 : (row 87).all (good 38302) = true := by decide +kernel

private theorem good_38302_88 : (row 88).all (good 38302) = true := by decide +kernel

private theorem good_38302_93 : (row 93).all (good 38302) = true := by decide +kernel

private theorem good_38302_94 : (row 94).all (good 38302) = true := by decide +kernel

private theorem good_38302_102 : (row 102).all (good 38302) = true := by decide +kernel

private theorem good_38302_104 : (row 104).all (good 38302) = true := by decide +kernel

private theorem good_38302_105 : (row 105).all (good 38302) = true := by decide +kernel

private theorem good_38302_107 : (row 107).all (good 38302) = true := by decide +kernel

private theorem good_38302_119 : (row 119).all (good 38302) = true := by decide +kernel

private theorem good_38302_124 : (row 124).all (good 38302) = true := by decide +kernel

private theorem good_38302_125 : (row 125).all (good 38302) = true := by decide +kernel

private theorem good_38302_130 : (row 130).all (good 38302) = true := by decide +kernel

private theorem good_38302_137 : (row 137).all (good 38302) = true := by decide +kernel

private theorem good_38302_139 : (row 139).all (good 38302) = true := by decide +kernel

private theorem good_38302_140 : (row 140).all (good 38302) = true := by decide +kernel

private theorem good_38302_147 : (row 147).all (good 38302) = true := by decide +kernel

private theorem good_38302_177 : (row 177).all (good 38302) = true := by decide +kernel

private theorem good_38302_183 : (row 183).all (good 38302) = true := by decide +kernel

private theorem good_38302_199 : (row 199).all (good 38302) = true := by decide +kernel

private theorem good_38302_209 : (row 209).all (good 38302) = true := by decide +kernel

private theorem good_38302_213 : (row 213).all (good 38302) = true := by decide +kernel

private theorem good_38302_223 : (row 223).all (good 38302) = true := by decide +kernel

private theorem good_38302_239 : (row 239).all (good 38302) = true := by decide +kernel

private theorem good_38302_245 : (row 245).all (good 38302) = true := by decide +kernel

private theorem good_38302_all : digits.all (fun a => (row a).all (good 38302)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_38302_0, good_38302_7, good_38302_8, good_38302_10, good_38302_17, good_38302_22, good_38302_23, good_38302_28, good_38302_40, good_38302_42, good_38302_43, good_38302_45, good_38302_53, good_38302_54, good_38302_59, good_38302_60, good_38302_87, good_38302_88, good_38302_93, good_38302_94, good_38302_102, good_38302_104, good_38302_105, good_38302_107, good_38302_119, good_38302_124, good_38302_125, good_38302_130, good_38302_137, good_38302_139, good_38302_140, good_38302_147, good_38302_177, good_38302_183, good_38302_199, good_38302_209, good_38302_213, good_38302_223, good_38302_239, good_38302_245, Bool.and_true]

private theorem base_good_38302 : base.all (good 38302) = true := by

  change (digits.flatMap row).all (good 38302) = true

  rw [List.all_flatMap]

  exact good_38302_all

private theorem good_56594_0 : (row 0).all (good 56594) = true := by decide +kernel

private theorem good_56594_7 : (row 7).all (good 56594) = true := by decide +kernel

private theorem good_56594_8 : (row 8).all (good 56594) = true := by decide +kernel

private theorem good_56594_10 : (row 10).all (good 56594) = true := by decide +kernel

private theorem good_56594_17 : (row 17).all (good 56594) = true := by decide +kernel

private theorem good_56594_22 : (row 22).all (good 56594) = true := by decide +kernel

private theorem good_56594_23 : (row 23).all (good 56594) = true := by decide +kernel

private theorem good_56594_28 : (row 28).all (good 56594) = true := by decide +kernel

private theorem good_56594_40 : (row 40).all (good 56594) = true := by decide +kernel

private theorem good_56594_42 : (row 42).all (good 56594) = true := by decide +kernel

private theorem good_56594_43 : (row 43).all (good 56594) = true := by decide +kernel

private theorem good_56594_45 : (row 45).all (good 56594) = true := by decide +kernel

private theorem good_56594_53 : (row 53).all (good 56594) = true := by decide +kernel

private theorem good_56594_54 : (row 54).all (good 56594) = true := by decide +kernel

private theorem good_56594_59 : (row 59).all (good 56594) = true := by decide +kernel

private theorem good_56594_60 : (row 60).all (good 56594) = true := by decide +kernel

private theorem good_56594_87 : (row 87).all (good 56594) = true := by decide +kernel

private theorem good_56594_88 : (row 88).all (good 56594) = true := by decide +kernel

private theorem good_56594_93 : (row 93).all (good 56594) = true := by decide +kernel

private theorem good_56594_94 : (row 94).all (good 56594) = true := by decide +kernel

private theorem good_56594_102 : (row 102).all (good 56594) = true := by decide +kernel

private theorem good_56594_104 : (row 104).all (good 56594) = true := by decide +kernel

private theorem good_56594_105 : (row 105).all (good 56594) = true := by decide +kernel

private theorem good_56594_107 : (row 107).all (good 56594) = true := by decide +kernel

private theorem good_56594_119 : (row 119).all (good 56594) = true := by decide +kernel

private theorem good_56594_124 : (row 124).all (good 56594) = true := by decide +kernel

private theorem good_56594_125 : (row 125).all (good 56594) = true := by decide +kernel

private theorem good_56594_130 : (row 130).all (good 56594) = true := by decide +kernel

private theorem good_56594_137 : (row 137).all (good 56594) = true := by decide +kernel

private theorem good_56594_139 : (row 139).all (good 56594) = true := by decide +kernel

private theorem good_56594_140 : (row 140).all (good 56594) = true := by decide +kernel

private theorem good_56594_147 : (row 147).all (good 56594) = true := by decide +kernel

private theorem good_56594_177 : (row 177).all (good 56594) = true := by decide +kernel

private theorem good_56594_183 : (row 183).all (good 56594) = true := by decide +kernel

private theorem good_56594_199 : (row 199).all (good 56594) = true := by decide +kernel

private theorem good_56594_209 : (row 209).all (good 56594) = true := by decide +kernel

private theorem good_56594_213 : (row 213).all (good 56594) = true := by decide +kernel

private theorem good_56594_223 : (row 223).all (good 56594) = true := by decide +kernel

private theorem good_56594_239 : (row 239).all (good 56594) = true := by decide +kernel

private theorem good_56594_245 : (row 245).all (good 56594) = true := by decide +kernel

private theorem good_56594_all : digits.all (fun a => (row a).all (good 56594)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_56594_0, good_56594_7, good_56594_8, good_56594_10, good_56594_17, good_56594_22, good_56594_23, good_56594_28, good_56594_40, good_56594_42, good_56594_43, good_56594_45, good_56594_53, good_56594_54, good_56594_59, good_56594_60, good_56594_87, good_56594_88, good_56594_93, good_56594_94, good_56594_102, good_56594_104, good_56594_105, good_56594_107, good_56594_119, good_56594_124, good_56594_125, good_56594_130, good_56594_137, good_56594_139, good_56594_140, good_56594_147, good_56594_177, good_56594_183, good_56594_199, good_56594_209, good_56594_213, good_56594_223, good_56594_239, good_56594_245, Bool.and_true]

private theorem base_good_56594 : base.all (good 56594) = true := by

  change (digits.flatMap row).all (good 56594) = true

  rw [List.all_flatMap]

  exact good_56594_all

private theorem good_38428_0 : (row 0).all (good 38428) = true := by decide +kernel

private theorem good_38428_7 : (row 7).all (good 38428) = true := by decide +kernel

private theorem good_38428_8 : (row 8).all (good 38428) = true := by decide +kernel

private theorem good_38428_10 : (row 10).all (good 38428) = true := by decide +kernel

private theorem good_38428_17 : (row 17).all (good 38428) = true := by decide +kernel

private theorem good_38428_22 : (row 22).all (good 38428) = true := by decide +kernel

private theorem good_38428_23 : (row 23).all (good 38428) = true := by decide +kernel

private theorem good_38428_28 : (row 28).all (good 38428) = true := by decide +kernel

private theorem good_38428_40 : (row 40).all (good 38428) = true := by decide +kernel

private theorem good_38428_42 : (row 42).all (good 38428) = true := by decide +kernel

private theorem good_38428_43 : (row 43).all (good 38428) = true := by decide +kernel

private theorem good_38428_45 : (row 45).all (good 38428) = true := by decide +kernel

private theorem good_38428_53 : (row 53).all (good 38428) = true := by decide +kernel

private theorem good_38428_54 : (row 54).all (good 38428) = true := by decide +kernel

private theorem good_38428_59 : (row 59).all (good 38428) = true := by decide +kernel

private theorem good_38428_60 : (row 60).all (good 38428) = true := by decide +kernel

private theorem good_38428_87 : (row 87).all (good 38428) = true := by decide +kernel

private theorem good_38428_88 : (row 88).all (good 38428) = true := by decide +kernel

private theorem good_38428_93 : (row 93).all (good 38428) = true := by decide +kernel

private theorem good_38428_94 : (row 94).all (good 38428) = true := by decide +kernel

private theorem good_38428_102 : (row 102).all (good 38428) = true := by decide +kernel

private theorem good_38428_104 : (row 104).all (good 38428) = true := by decide +kernel

private theorem good_38428_105 : (row 105).all (good 38428) = true := by decide +kernel

private theorem good_38428_107 : (row 107).all (good 38428) = true := by decide +kernel

private theorem good_38428_119 : (row 119).all (good 38428) = true := by decide +kernel

private theorem good_38428_124 : (row 124).all (good 38428) = true := by decide +kernel

private theorem good_38428_125 : (row 125).all (good 38428) = true := by decide +kernel

private theorem good_38428_130 : (row 130).all (good 38428) = true := by decide +kernel

private theorem good_38428_137 : (row 137).all (good 38428) = true := by decide +kernel

private theorem good_38428_139 : (row 139).all (good 38428) = true := by decide +kernel

private theorem good_38428_140 : (row 140).all (good 38428) = true := by decide +kernel

private theorem good_38428_147 : (row 147).all (good 38428) = true := by decide +kernel

private theorem good_38428_177 : (row 177).all (good 38428) = true := by decide +kernel

private theorem good_38428_183 : (row 183).all (good 38428) = true := by decide +kernel

private theorem good_38428_199 : (row 199).all (good 38428) = true := by decide +kernel

private theorem good_38428_209 : (row 209).all (good 38428) = true := by decide +kernel

private theorem good_38428_213 : (row 213).all (good 38428) = true := by decide +kernel

private theorem good_38428_223 : (row 223).all (good 38428) = true := by decide +kernel

private theorem good_38428_239 : (row 239).all (good 38428) = true := by decide +kernel

private theorem good_38428_245 : (row 245).all (good 38428) = true := by decide +kernel

private theorem good_38428_all : digits.all (fun a => (row a).all (good 38428)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_38428_0, good_38428_7, good_38428_8, good_38428_10, good_38428_17, good_38428_22, good_38428_23, good_38428_28, good_38428_40, good_38428_42, good_38428_43, good_38428_45, good_38428_53, good_38428_54, good_38428_59, good_38428_60, good_38428_87, good_38428_88, good_38428_93, good_38428_94, good_38428_102, good_38428_104, good_38428_105, good_38428_107, good_38428_119, good_38428_124, good_38428_125, good_38428_130, good_38428_137, good_38428_139, good_38428_140, good_38428_147, good_38428_177, good_38428_183, good_38428_199, good_38428_209, good_38428_213, good_38428_223, good_38428_239, good_38428_245, Bool.and_true]

private theorem base_good_38428 : base.all (good 38428) = true := by

  change (digits.flatMap row).all (good 38428) = true

  rw [List.all_flatMap]

  exact good_38428_all

private theorem good_7170_0 : (row 0).all (good 7170) = true := by decide +kernel

private theorem good_7170_7 : (row 7).all (good 7170) = true := by decide +kernel

private theorem good_7170_8 : (row 8).all (good 7170) = true := by decide +kernel

private theorem good_7170_10 : (row 10).all (good 7170) = true := by decide +kernel

private theorem good_7170_17 : (row 17).all (good 7170) = true := by decide +kernel

private theorem good_7170_22 : (row 22).all (good 7170) = true := by decide +kernel

private theorem good_7170_23 : (row 23).all (good 7170) = true := by decide +kernel

private theorem good_7170_28 : (row 28).all (good 7170) = true := by decide +kernel

private theorem good_7170_40 : (row 40).all (good 7170) = true := by decide +kernel

private theorem good_7170_42 : (row 42).all (good 7170) = true := by decide +kernel

private theorem good_7170_43 : (row 43).all (good 7170) = true := by decide +kernel

private theorem good_7170_45 : (row 45).all (good 7170) = true := by decide +kernel

private theorem good_7170_53 : (row 53).all (good 7170) = true := by decide +kernel

private theorem good_7170_54 : (row 54).all (good 7170) = true := by decide +kernel

private theorem good_7170_59 : (row 59).all (good 7170) = true := by decide +kernel

private theorem good_7170_60 : (row 60).all (good 7170) = true := by decide +kernel

private theorem good_7170_87 : (row 87).all (good 7170) = true := by decide +kernel

private theorem good_7170_88 : (row 88).all (good 7170) = true := by decide +kernel

private theorem good_7170_93 : (row 93).all (good 7170) = true := by decide +kernel

private theorem good_7170_94 : (row 94).all (good 7170) = true := by decide +kernel

private theorem good_7170_102 : (row 102).all (good 7170) = true := by decide +kernel

private theorem good_7170_104 : (row 104).all (good 7170) = true := by decide +kernel

private theorem good_7170_105 : (row 105).all (good 7170) = true := by decide +kernel

private theorem good_7170_107 : (row 107).all (good 7170) = true := by decide +kernel

private theorem good_7170_119 : (row 119).all (good 7170) = true := by decide +kernel

private theorem good_7170_124 : (row 124).all (good 7170) = true := by decide +kernel

private theorem good_7170_125 : (row 125).all (good 7170) = true := by decide +kernel

private theorem good_7170_130 : (row 130).all (good 7170) = true := by decide +kernel

private theorem good_7170_137 : (row 137).all (good 7170) = true := by decide +kernel

private theorem good_7170_139 : (row 139).all (good 7170) = true := by decide +kernel

private theorem good_7170_140 : (row 140).all (good 7170) = true := by decide +kernel

private theorem good_7170_147 : (row 147).all (good 7170) = true := by decide +kernel

private theorem good_7170_177 : (row 177).all (good 7170) = true := by decide +kernel

private theorem good_7170_183 : (row 183).all (good 7170) = true := by decide +kernel

private theorem good_7170_199 : (row 199).all (good 7170) = true := by decide +kernel

private theorem good_7170_209 : (row 209).all (good 7170) = true := by decide +kernel

private theorem good_7170_213 : (row 213).all (good 7170) = true := by decide +kernel

private theorem good_7170_223 : (row 223).all (good 7170) = true := by decide +kernel

private theorem good_7170_239 : (row 239).all (good 7170) = true := by decide +kernel

private theorem good_7170_245 : (row 245).all (good 7170) = true := by decide +kernel

private theorem good_7170_all : digits.all (fun a => (row a).all (good 7170)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_7170_0, good_7170_7, good_7170_8, good_7170_10, good_7170_17, good_7170_22, good_7170_23, good_7170_28, good_7170_40, good_7170_42, good_7170_43, good_7170_45, good_7170_53, good_7170_54, good_7170_59, good_7170_60, good_7170_87, good_7170_88, good_7170_93, good_7170_94, good_7170_102, good_7170_104, good_7170_105, good_7170_107, good_7170_119, good_7170_124, good_7170_125, good_7170_130, good_7170_137, good_7170_139, good_7170_140, good_7170_147, good_7170_177, good_7170_183, good_7170_199, good_7170_209, good_7170_213, good_7170_223, good_7170_239, good_7170_245, Bool.and_true]

private theorem base_good_7170 : base.all (good 7170) = true := by

  change (digits.flatMap row).all (good 7170) = true

  rw [List.all_flatMap]

  exact good_7170_all

private theorem good_17261_0 : (row 0).all (good 17261) = true := by decide +kernel

private theorem good_17261_7 : (row 7).all (good 17261) = true := by decide +kernel

private theorem good_17261_8 : (row 8).all (good 17261) = true := by decide +kernel

private theorem good_17261_10 : (row 10).all (good 17261) = true := by decide +kernel

private theorem good_17261_17 : (row 17).all (good 17261) = true := by decide +kernel

private theorem good_17261_22 : (row 22).all (good 17261) = true := by decide +kernel

private theorem good_17261_23 : (row 23).all (good 17261) = true := by decide +kernel

private theorem good_17261_28 : (row 28).all (good 17261) = true := by decide +kernel

private theorem good_17261_40 : (row 40).all (good 17261) = true := by decide +kernel

private theorem good_17261_42 : (row 42).all (good 17261) = true := by decide +kernel

private theorem good_17261_43 : (row 43).all (good 17261) = true := by decide +kernel

private theorem good_17261_45 : (row 45).all (good 17261) = true := by decide +kernel

private theorem good_17261_53 : (row 53).all (good 17261) = true := by decide +kernel

private theorem good_17261_54 : (row 54).all (good 17261) = true := by decide +kernel

private theorem good_17261_59 : (row 59).all (good 17261) = true := by decide +kernel

private theorem good_17261_60 : (row 60).all (good 17261) = true := by decide +kernel

private theorem good_17261_87 : (row 87).all (good 17261) = true := by decide +kernel

private theorem good_17261_88 : (row 88).all (good 17261) = true := by decide +kernel

private theorem good_17261_93 : (row 93).all (good 17261) = true := by decide +kernel

private theorem good_17261_94 : (row 94).all (good 17261) = true := by decide +kernel

private theorem good_17261_102 : (row 102).all (good 17261) = true := by decide +kernel

private theorem good_17261_104 : (row 104).all (good 17261) = true := by decide +kernel

private theorem good_17261_105 : (row 105).all (good 17261) = true := by decide +kernel

private theorem good_17261_107 : (row 107).all (good 17261) = true := by decide +kernel

private theorem good_17261_119 : (row 119).all (good 17261) = true := by decide +kernel

private theorem good_17261_124 : (row 124).all (good 17261) = true := by decide +kernel

private theorem good_17261_125 : (row 125).all (good 17261) = true := by decide +kernel

private theorem good_17261_130 : (row 130).all (good 17261) = true := by decide +kernel

private theorem good_17261_137 : (row 137).all (good 17261) = true := by decide +kernel

private theorem good_17261_139 : (row 139).all (good 17261) = true := by decide +kernel

private theorem good_17261_140 : (row 140).all (good 17261) = true := by decide +kernel

private theorem good_17261_147 : (row 147).all (good 17261) = true := by decide +kernel

private theorem good_17261_177 : (row 177).all (good 17261) = true := by decide +kernel

private theorem good_17261_183 : (row 183).all (good 17261) = true := by decide +kernel

private theorem good_17261_199 : (row 199).all (good 17261) = true := by decide +kernel

private theorem good_17261_209 : (row 209).all (good 17261) = true := by decide +kernel

private theorem good_17261_213 : (row 213).all (good 17261) = true := by decide +kernel

private theorem good_17261_223 : (row 223).all (good 17261) = true := by decide +kernel

private theorem good_17261_239 : (row 239).all (good 17261) = true := by decide +kernel

private theorem good_17261_245 : (row 245).all (good 17261) = true := by decide +kernel

private theorem good_17261_all : digits.all (fun a => (row a).all (good 17261)) = true := by

  simp only [digits, List.all_cons, List.all_nil, good_17261_0, good_17261_7, good_17261_8, good_17261_10, good_17261_17, good_17261_22, good_17261_23, good_17261_28, good_17261_40, good_17261_42, good_17261_43, good_17261_45, good_17261_53, good_17261_54, good_17261_59, good_17261_60, good_17261_87, good_17261_88, good_17261_93, good_17261_94, good_17261_102, good_17261_104, good_17261_105, good_17261_107, good_17261_119, good_17261_124, good_17261_125, good_17261_130, good_17261_137, good_17261_139, good_17261_140, good_17261_147, good_17261_177, good_17261_183, good_17261_199, good_17261_209, good_17261_213, good_17261_223, good_17261_239, good_17261_245, Bool.and_true]

private theorem base_good_17261 : base.all (good 17261) = true := by

  change (digits.flatMap row).all (good 17261) = true

  rw [List.all_flatMap]

  exact good_17261_all

private theorem free0 : ThreeAPFree {a | a ∈ base} := shiftedRows_free (by decide : 275 ≠ 0) digits shifts digits_verified

private theorem free1 : ThreeAPFree {a | a ∈ (2136 :: base)} := by
  refine insertionCheck_sound (base) member 2136 ?_ free0 ?_
  · exact base_covered
  · change (base).all (good 2136) = true
    exact base_good_2136

private theorem free2 : ThreeAPFree {a | a ∈ (53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (2136 :: base) member 53868 ?_ free1 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (2136 :: base).all (good 53868) = true
    simp only [List.all_cons, base_good_53868, Bool.and_true]
    decide +kernel

private theorem free3 : ThreeAPFree {a | a ∈ (56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (53868 :: 2136 :: base) member 56720 ?_ free2 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (53868 :: 2136 :: base).all (good 56720) = true
    simp only [List.all_cons, base_good_56720, Bool.and_true]
    decide +kernel

private theorem free4 : ThreeAPFree {a | a ∈ (41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (56720 :: 53868 :: 2136 :: base) member 41154 ?_ free3 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (56720 :: 53868 :: 2136 :: base).all (good 41154) = true
    simp only [List.all_cons, base_good_41154, Bool.and_true]
    decide +kernel

private theorem free5 : ThreeAPFree {a | a ∈ (12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (41154 :: 56720 :: 53868 :: 2136 :: base) member 12227 ?_ free4 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (41154 :: 56720 :: 53868 :: 2136 :: base).all (good 12227) = true
    simp only [List.all_cons, base_good_12227, Bool.and_true]
    decide +kernel

private theorem free6 : ThreeAPFree {a | a ∈ (38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base) member 38302 ?_ free5 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base).all (good 38302) = true
    simp only [List.all_cons, base_good_38302, Bool.and_true]
    decide +kernel

private theorem free7 : ThreeAPFree {a | a ∈ (56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base) member 56594 ?_ free6 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base).all (good 56594) = true
    simp only [List.all_cons, base_good_56594, Bool.and_true]
    decide +kernel

private theorem free8 : ThreeAPFree {a | a ∈ (38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base) member 38428 ?_ free7 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base).all (good 38428) = true
    simp only [List.all_cons, base_good_38428, Bool.and_true]
    decide +kernel

private theorem free9 : ThreeAPFree {a | a ∈ (7170 :: 38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base) member 7170 ?_ free8 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base).all (good 7170) = true
    simp only [List.all_cons, base_good_7170, Bool.and_true]
    decide +kernel

private theorem free10 : ThreeAPFree {a | a ∈ (17261 :: 7170 :: 38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base)} := by
  refine insertionCheck_sound (7170 :: 38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base) member 17261 ?_ free9 ?_
  · simp only [List.all_cons, base_covered, Bool.and_true]
    decide +kernel
  · change (7170 :: 38428 :: 56594 :: 38302 :: 12227 :: 41154 :: 56720 :: 53868 :: 2136 :: base).all (good 17261) = true
    simp only [List.all_cons, base_good_17261, Bool.and_true]
    decide +kernel

theorem free : ThreeAPFree {x | x ∈ points} := free10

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

theorem cardinality : points.toFinset.card = 1610 := by
  rw [List.toFinset_card_of_nodup points_nodup, points, List.length_append,
    List.length_reverse, base, shiftedRows, List.length_flatMap]
  simp only [List.length_map]
  rfl

theorem certificate : ∃ s : Finset (ZMod 75625), s.card = 1610 ∧ ThreeAPFree (s : Set (ZMod 75625)) := by
  refine ⟨points.toFinset, cardinality, ?_⟩
  apply ThreeAPFree.mono _ free
  intro a ha
  exact List.mem_toFinset.mp ha

end ExplicitCyclic1610
