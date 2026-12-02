import OMAStatements.S_oeis_a347259
import Mathlib

namespace A347259Cert

/-- Odd trial division with a structural fuel parameter for kernel reduction. -/
def firstDivisor (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, k =>
    if n < k * k then n
    else if n % k = 0 then k
    else firstDivisor n fuel (k + 2)

theorem firstDivisor_eq (n fuel k : ℕ) (hk : 1 ≤ k) (h : n < k + fuel) :
    firstDivisor n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    have hk' : k ≤ k * k := by simpa using Nat.mul_le_mul_left k hk
    have he : n < k * k := by omega
    rw [firstDivisor, Nat.minFacAux, if_pos he]
  | succ fuel ih =>
    rw [firstDivisor, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> first | rfl | apply ih <;> omega

def leastFactor (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else firstDivisor n n 3

theorem leastFactor_eq (n : ℕ) : leastFactor n = n.minFac := by
  rw [leastFactor, Nat.minFac_eq, firstDivisor_eq n n 3 (by omega) (by omega)]
  simp only [Nat.dvd_iff_mod_eq_zero]

def primeFlag (n : ℕ) : Bool := (2 ≤ n) && (leastFactor n == n)

theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  simp [primeFlag, leastFactor_eq, Nat.prime_def_minFac]

def semiprimeFlag (n : ℕ) : Bool :=
  (2 ≤ n) && primeFlag (n / leastFactor n)

theorem semiprimeFlag_iff (n : ℕ) :
    semiprimeFlag n = true ↔ ArithmeticFunction.cardFactors n = 2 := by
  rcases n with _ | _ | n
  · simp [semiprimeFlag, ArithmeticFunction.cardFactors_apply]
  · simp [semiprimeFlag, ArithmeticFunction.cardFactors_apply]
  change semiprimeFlag (n+2) = true ↔ ArithmeticFunction.cardFactors (n+2) = 2
  have hn : 2 ≤ n + 2 := by omega
  have hf := Nat.minFac_prime (n := n + 2) (by omega)
  have hd := Nat.div_mul_cancel (Nat.minFac_dvd (n + 2))
  have hq : (n + 2) / (n + 2).minFac ≠ 0 := by
    intro he
    rw [he, Nat.zero_mul] at hd
    omega
  have hcard := ArithmeticFunction.cardFactors_mul hq hf.ne_zero
  rw [hd, ArithmeticFunction.cardFactors_apply_prime hf] at hcard
  simp only [semiprimeFlag, decide_eq_true hn, Bool.true_and, leastFactor_eq, primeFlag_iff]
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  omega

end A347259Cert

namespace A347259Cert

/-- Pack a block of `2^depth` consecutive truth values in ascending bit order. -/
def pack (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => if f start then 1 else 0
  | d + 1, start =>
    let size := 2^d
    (pack f d start % 2^size) ||| (pack f d (start+size) <<< size)

theorem pack_bit (f : ℕ → Bool) (d start i : ℕ) (hi : i < 2^d) :
    (pack f d start).testBit i = f (start+i) := by
  induction d generalizing start i with
  | zero =>
    have e : i = 0 := by simpa using hi
    subst i
    simp only [pack,Nat.add_zero]
    cases f start <;> decide
  | succ d ih =>
    rw [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases h : i < 2^d
    · simp [h, Nat.not_le_of_gt h, ih _ _ h]
    · have hle := Nat.le_of_not_gt h
      have h' : i - 2^d < 2^d := by
        rw [pow_succ] at hi
        omega
      simp [h, hle, ih _ _ h', show start+2^d+(i-2^d) = start+i by omega]

theorem packed_prime {d pr : ℕ} (hd : pack primeFlag d 0 = pr) {i : ℕ} (hi : i < 2^d) :
    pr.testBit i = true ↔ i.Prime := by
  rw [← hd,pack_bit _ _ _ _ hi,Nat.zero_add,primeFlag_iff]

theorem packed_semi {d H rev : ℕ} (hd : pack (fun i => semiprimeFlag (2*(H-i)+1)) d 0 = rev)
    (hsize : H < 2^d) {k : ℕ} (hk : k ≤ H) :
    rev.testBit (H-k) = true ↔ ArithmeticFunction.cardFactors (2*k+1) = 2 := by
  rw [← hd,pack_bit _ _ _ _ (by omega),Nat.zero_add,show H-(H-k) = k by omega,semiprimeFlag_iff]

open OMA.S_oeis_a347259 in
theorem exists_ways_nonzero {n P : ℕ} (hp : P.Prime) (hn : ways P = n) : a n ≠ 0 := by
  have h := Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ways p = n}) ⟨P,hp,hn⟩
  exact h.1.ne_zero

end A347259Cert

namespace OMA.S_oeis_a347259

/-- The nibble at position `i` contains the number of set bits in the byte `i`. -/
private def byteWeights : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteWeight (n : ℕ) : ℕ :=
  (byteWeights >>> (4 * (n % 256))) % 16

private def lowCount (width mask : ℕ) : ℕ :=
  Nat.count (fun i => mask.testBit i = true) width

private theorem lowCount_mod (width mask : ℕ) :
    lowCount width (mask % 2 ^ width) = lowCount width mask := by
  unfold lowCount
  apply Nat.le_antisymm <;> apply Nat.count_mono_left <;>
    intro i hi <;> simp [Nat.testBit_mod_two_pow, hi]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem byteWeights_correct :
    ∀ n : Fin 256, byteWeight n = lowCount 8 n := by decide

private theorem byteWeight_eq (n : ℕ) : byteWeight n = lowCount 8 n := by
  let x : Fin 256 := ⟨n % 256, Nat.mod_lt n (by decide)⟩
  have hx := byteWeights_correct x
  calc
    byteWeight n = byteWeight x := by simp [byteWeight, x]
    _ = lowCount 8 (n % 2 ^ 8) := hx
    _ = lowCount 8 n := lowCount_mod _ _

/-- Count the low `8 * 2 ^ depth` bits, splitting large integers into two equal halves. -/
def treeWeight : ℕ → ℕ → ℕ
  | 0, mask => byteWeight mask
  | depth + 1, mask =>
    if mask = 0 then 0 else
      let half := 8 * 2 ^ depth
      treeWeight depth (mask % 2 ^ half) + treeWeight depth (mask >>> half)

theorem treeWeight_eq (depth mask : ℕ) :
    treeWeight depth mask =
      ((Finset.range (8 * 2 ^ depth)).filter (fun i => mask.testBit i = true)).card := by
  change treeWeight depth mask = _
  rw [← Nat.count_eq_card_filter_range]
  change treeWeight depth mask = lowCount _ _
  induction depth generalizing mask with
  | zero => simpa [treeWeight] using byteWeight_eq mask
  | succ d ih =>
    rw [treeWeight]
    split
    · subst mask
      simp [lowCount]
    · dsimp only
      rw [ih, ih, lowCount_mod]
      have hw : 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d := by
        rw [pow_succ]; omega
      rw [hw]
      unfold lowCount
      simp only [Nat.count_add, Nat.testBit_shiftRight]

def packedOddWays (H h depth pr rev : ℕ) : ℕ :=
  treeWeight depth ((pr &&& (rev >>> (H-h))) % 2 ^ (h+1))

theorem odd_ways_eq_packed {H h depth pr rev : ℕ} (hh : h ≤ H)
    (hd : h < 8 * 2 ^ depth)
    (hp : ∀ i ≤ h, pr.testBit i = true ↔ Nat.Prime i)
    (hs : ∀ k ≤ H, rev.testBit (H-k) = true ↔
      ArithmeticFunction.cardFactors (2*k+1) = 2) :
    ways (2*h+1) = packedOddWays H h depth pr rev := by
  unfold ways packedOddWays
  rw [treeWeight_eq]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
    Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hi : i ≤ h
  · have hi' : H-h+i = H-(h-i) := by omega
    have hsub : 2*h+1-2*i = 2*(h-i)+1 := by omega
    have hwithin : i < 8 * 2 ^ depth := lt_of_le_of_lt hi hd
    have houter : i < 2*h+1 := by omega
    have hdouble : 2*i < 2*h+1 := by omega
    have hlow : i < h+1 := by omega
    simp only [hi', hp i hi, hs (h-i) (by omega), ← hsub, hwithin, houter,
      hdouble, hlow, true_and, and_true]
  · omega

end OMA.S_oeis_a347259

namespace A347259Wide

/-- One coefficient per eighteen bits; addition never crosses a coefficient boundary. -/
def sparse (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => if f s then 1 else 0
  | d+1, s => 2^(18*2^d) * sparse f d (s+2^d) + sparse f d s

theorem sparse_bound (f : ℕ → Bool) (d s : ℕ) : sparse f d s < 2^(18*2^d) := by
  induction d generalizing s with
  | zero => simp [sparse]; split <;> decide
  | succ d ih =>
    rw [sparse,show 18*2^(d+1) = 18*2^d + 18*2^d by rw [pow_succ]; omega,pow_add]
    calc
      _ < 2^(18*2^d)*(sparse f d (s+2^d)+1) := by rw [Nat.mul_add_one]; exact Nat.add_lt_add_left (ih s) _
      _ ≤ _ := Nat.mul_le_mul_left _ (ih _)

theorem sparse_bits (f : ℕ → Bool) (d s j : ℕ) : (sparse f d s).testBit j =
    (decide (j < 18*2^d) && decide (j%18=0) && f (s+j/18)) := by
  induction d generalizing s j with
  | zero =>
    rw [sparse]
    by_cases hz : j=0
    · subst j; cases f s <;> rfl
    have he : ¬(j < 18 ∧ j%18=0) := by omega
    have hp : 1 < 2^j := Nat.one_lt_two_pow (by omega)
    cases f s <;> simp only [Bool.false_eq_true,if_false,if_true,one_pow,pow_zero,Nat.mul_one,
      Nat.zero_testBit,Nat.testBit_lt_two_pow hp] <;> simp_all
  | succ d ih =>
    rw [sparse,Nat.testBit_two_pow_mul_add _ (sparse_bound f d s)]
    have e : 18*2^(d+1) = 18*2^d+18*2^d := by rw [pow_succ]; omega
    rw [e]
    split
    · rename_i h
      simp [ih,h,show j<18*2^d+18*2^d by omega]
    · rename_i h
      rw [ih]
      have a : (j-18*2^d < 18*2^d) ↔ j<18*2^d+18*2^d := by omega
      have b : (j-18*2^d)%18=j%18 := by omega
      have c : s+2^d+(j-18*2^d)/18=s+j/18 := by omega
      simp only [a,b,c]

theorem sparse_mod (f : ℕ → Bool) (d s : ℕ) :
    sparse f d s ≡ Nat.count (fun i => f (s+i) = true) (2^d) [MOD 262143] := by
  induction d generalizing s with
  | zero => simp [sparse,Nat.count_one]; rfl
  | succ d ih =>
    rw [sparse,show 2^(d+1)=2^d+2^d by rw [pow_succ]; omega,Nat.count_add]
    have hbase : 2^18 ≡ 1 [MOD 262143] := by decide
    have hpow : 2^(18*2^d) ≡ 1 [MOD 262143] := by simpa [pow_mul] using hbase.pow (2^d)
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ((hpow.mul (ih (s+2^d))).add (ih s))

theorem sparse_ext {f g : ℕ → Bool} {d s t : ℕ}
    (heq : ∀ i < 2^d, f (s+i)=g (t+i)) : sparse f d s = sparse g d t := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [sparse_bits,sparse_bits]
  by_cases h : j<18*2^d
  · rw [heq _ (by omega)]
  · simp [h]

def widen : ℕ → ℕ → ℕ
  | 0,x => if x.testBit 0 then 1 else 0
  | d+1,x =>
    2^(18*2^d)*widen d (x >>> 2^d) + widen d (x%2^(2^d))

theorem widen_eq (d x : ℕ) : widen d x = sparse x.testBit d 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [widen,sparse,ih,ih]
    congr 1
    · congr 1
      apply sparse_ext
      intro i hi
      simp [Nat.testBit_shiftRight]
    · apply sparse_ext
      intro i hi
      simp [Nat.testBit_mod_two_pow,hi]

def sliced (d h pr rev : ℕ) : ℕ :=
  let H := 2^d-1
  (widen d pr &&& (widen d rev >>> (18*(H-h)))) % 262143

open OMA.S_oeis_a347259 in
theorem wide_ways {d h pr rev : ℕ} (hd : 2^d < 262143) (hh : h < 2^d)
    (hp : ∀ i ≤ h, pr.testBit i = true ↔ Nat.Prime i)
    (hs : ∀ k ≤ 2^d-1, rev.testBit (2^d-1-k) = true ↔ ArithmeticFunction.cardFactors (2*k+1)=2) :
    ways (2*h+1) = sliced d h pr rev := by
  let H := 2^d-1
  let f := fun i => pr.testBit i && decide (i ≤ h) && rev.testBit (H-h+i)
  have iden : sparse pr.testBit d 0 &&& (sparse rev.testBit d 0 >>> (18*(H-h))) = sparse f d 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_shiftRight,sparse_bits,sparse_bits,sparse_bits]
    have e : (18*(H-h)+j<18*2^d) ↔ j/18 ≤ h := by dsimp [H]; omega
    have b : (18*(H-h)+j)%18=j%18 := by omega
    have c : (18*(H-h)+j)/18=H-h+j/18 := by omega
    simp only [e,b,c,Nat.zero_add,f]
    ac_rfl
  unfold sliced
  rw [widen_eq,widen_eq]
  change _ = (_ &&& (_ >>> (18*(H-h)))) % 262143
  rw [iden]
  have congr := sparse_mod f d 0
  change _ % _ = _ % _ at congr
  rw [congr,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.count_le (p := fun i => f (0+i)=true)) hd)]
  rw [Nat.count_eq_card_filter_range]
  unfold ways
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,f,Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hi : i ≤ h
  · have hi' : H-h+i = H-(h-i) := by dsimp [H]; omega
    have hsub : 2*h+1-2*i=2*(h-i)+1 := by omega
    rw [hi',hp i hi,hs (h-i) (by omega),← hsub]
    have small : i < 2^d := lt_of_le_of_lt hi hh
    simp [hi,small,show i < 2*h+1 by omega,show 2*i < 2*h+1 by omega]
  · simp [hi,show ¬2*i < 2*h+1 by omega]

end A347259Wide

namespace A347259Sieve

/-- Ones at positions `0,d,2d,...,(c-1)d`, using a geometric-series quotient. -/
def geometric (d c : ℕ) : ℕ := (2^(d*c)-1)/(2^d-1)

theorem geometric_lt (d c : ℕ) : geometric d c < 2^(d*c) := by
  have := Nat.div_le_self (2^(d*c)-1) (2^d-1)
  have h : 0 < (2:ℕ)^(d*c) := by positivity
  unfold geometric
  omega

theorem geometric_succ {d : ℕ} (hd : 0 < d) (c : ℕ) :
    geometric d (c+1) = 2^(d*c)*1 + geometric d c := by
  have hb : 2 ≤ (2:ℕ)^d := Nat.one_lt_two_pow (by omega)
  simp only [geometric,pow_mul,← Nat.geomSum_eq hb,Finset.sum_range_succ,Nat.mul_one]
  omega

theorem geometric_bits {d : ℕ} (hd : 0<d) (c n : ℕ) :
    (geometric d c).testBit n=true ↔ ∃ t<c, n=d*t := by
  induction c with
  | zero => simp [geometric]
  | succ c ih =>
    rw [geometric_succ hd,Nat.testBit_two_pow_mul_add 1 (geometric_lt d c)]
    by_cases hn : n < d*c
    · rw [if_pos hn,ih]
      constructor
      · rintro ⟨t,ht,rfl⟩; exact ⟨t,by omega,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,(Nat.mul_lt_mul_left hd).mp hn,rfl⟩
    · rw [if_neg hn,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
      constructor
      · intro h; exact ⟨c,Nat.lt_succ_self _,by omega⟩
      · rintro ⟨t,ht,rfl⟩
        have e : c ≤ t := by
          by_contra! h
          exact hn (Nat.mul_lt_mul_of_pos_left h hd)
        have : c=t := by omega
        simp [this]

def properMask (width d : ℕ) : ℕ :=
  (geometric d (width/d+1) <<< (2*d)) % 2^width

theorem properMask_bits {width d n : ℕ} (hd : 0<d) (hn : n<width) :
    (properMask width d).testBit n=true ↔ d<n ∧ d∣n := by
  simp only [properMask,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hn,decide_true,Bool.true_and,
    Bool.and_eq_true,decide_eq_true_eq,geometric_bits hd]
  constructor
  · rintro ⟨hle,t,ht,he⟩
    refine ⟨by omega,⟨t+2,?_⟩⟩
    rw [Nat.mul_add,Nat.mul_two]; omega
  · rintro ⟨hgt,t,rfl⟩
    have h' : d*1 < d*t := by simpa using hgt
    have ht : 2 ≤ t := (Nat.mul_lt_mul_left hd).mp h'
    have hle : 2*d ≤ d*t := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ ht
    have ht' : t ≤ width/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hn.le)
    refine ⟨hle,t-2,by omega,?_⟩
    rw [Nat.mul_sub,Nat.mul_two]; omega

/-- Union of proper multiples of the selected divisors in a dyadic interval. -/
def collect (width : ℕ) (includeD : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,s => if includeD s then properMask width s else 0
  | d+1,s => collect width includeD d s ||| collect width includeD d (s+2^d)

theorem collect_bits {width n : ℕ} (hn : n<width) (f : ℕ→Bool) (l s : ℕ) (hs : 0<s) :
    (collect width f l s).testBit n=true ↔ ∃ t, s≤t ∧ t<s+2^l ∧ f t=true ∧ t<n ∧ t∣n := by
  induction l generalizing s with
  | zero =>
    rw [collect]
    have e : (∃ t, s≤t ∧ t<s+2^0 ∧ f t=true ∧ t<n ∧ t∣n) ↔ f s=true ∧ s<n ∧ s∣n := by
      constructor
      · rintro ⟨t,ht,hlt,hrest⟩
        have : t=s := by simpa using (show t=s by omega)
        simpa [this] using hrest
      · intro h; exact ⟨s,le_rfl,by simp,h⟩
    rw [e]
    split <;> simp_all [properMask_bits hs hn]
  | succ l ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih _ hs,ih _ (Nat.add_pos_left hs _),pow_succ]
    constructor
    · rintro (⟨t,hl,hu,ht⟩|⟨t,hl,hu,ht⟩) <;> exact ⟨t,by omega,by omega,ht⟩
    · rintro ⟨t,hl,hu,ht⟩
      by_cases h : t<s+2^l
      · exact Or.inl ⟨t,hl,h,ht⟩
      · exact Or.inr ⟨t,by omega,by omega,ht⟩

end A347259Sieve

namespace A347259Sieve

/-- Reverse the low `2^d` odd positions of a bit vector and drop its even positions. -/
def reverseOdds : ℕ → ℕ → ℕ
  | 0,x => if x.testBit 1 then 1 else 0
  | l+1,x =>
    let size := 2^l
    (reverseOdds l (x >>> (2*size)) % 2^size) |||
        (reverseOdds l (x % 2^(2*size)) <<< size)

theorem reverseOdds_bit (d x i : ℕ) (hi : i < 2^d) :
    (reverseOdds d x).testBit i = x.testBit (2*(2^d-1-i)+1) := by
  induction d generalizing x i with
  | zero =>
    have e : i=0 := by simpa using hi
    subst i
    simp only [reverseOdds,pow_zero,Nat.sub_self,Nat.sub_zero,Nat.mul_zero,Nat.zero_add]
    cases x.testBit 1 <;> rfl
  | succ l ih =>
    rw [reverseOdds,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,pow_succ]
    rw [pow_succ] at hi
    have pos : 0 < (2:ℕ)^l := by positivity
    by_cases small : i < 2^l
    · simp only [small,Nat.not_le_of_gt small,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false]
      rw [ih _ _ small,Nat.testBit_shiftRight]
      congr 1; omega
    · have le := Nat.le_of_not_gt small
      simp only [small,le,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or]
      rw [ih _ _ (by omega),Nat.testBit_mod_two_pow]
      have bound : 2*(2^l-1-(i-2^l))+1 < 2*2^l := by omega
      rw [decide_eq_true bound,Bool.true_and]
      congr 1; omega

end A347259Sieve

namespace A347259Cert

theorem prime_iff_no_small {n : ℕ} (hn : n < 262144) :
    n.Prime ↔ 2 ≤ n ∧ ¬ ∃ d : ℕ, 2 ≤ d ∧ d ≤ 512 ∧ d < n ∧ d ∣ n := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨d, hd, _, hl, hdvd⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  · rintro ⟨h, hex⟩
    by_contra hc
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    have hb : n.minFac ≤ 512 := by
      by_contra! hl
      have hh := Nat.pow_le_pow_left (show 512 ≤ n.minFac by omega) 2
      omega
    exact hex ⟨n.minFac, hp.two_le, hb, (Nat.not_prime_iff_minFac_lt h).mp hc, Nat.minFac_dvd _⟩

open ArithmeticFunction

private theorem omega_ge_two {n : ℕ} (h : 2 ≤ n) (hc : ¬ n.Prime) : 2 ≤ cardFactors n := by
  have hp := cardFactors_pos_iff_one_lt.mpr (show 1 < n by omega)
  have he : cardFactors n ≠ 1 := fun he => hc (cardFactors_eq_one_iff_prime.mp he)
  omega

private theorem split_min {n : ℕ} (h : 2 ≤ n) :
    ∃ p m : ℕ, p.Prime ∧ n = p*m ∧ (∀ d : ℕ, 2 ≤ d → d ∣ n → p ≤ d) := by
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  exact ⟨n.minFac, m, Nat.minFac_prime (by omega), hm, fun _ => Nat.minFac_le_of_dvd⟩

theorem semiprime_iff_no_small_composite {n : ℕ} (hn : n < 262144) :
    cardFactors n = 2 ↔ (2 ≤ n ∧ ¬ n.Prime) ∧
      ¬ ∃ d : ℕ, 2 ≤ d ∧ d ≤ 4096 ∧ ¬ d.Prime ∧ d < n ∧ d ∣ n := by
  constructor
  · intro h
    have hn2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors n by omega)
    refine ⟨⟨hn2, fun hp => by have := cardFactors_eq_one_iff_prime.mpr hp; omega⟩, ?_⟩
    rintro ⟨d, hd, _, hc, hl, k, hk⟩
    have hk2 : 2 ≤ k := by by_contra! hle; interval_cases k <;> simp_all
    have hd2 := omega_ge_two hd hc
    have hkp := cardFactors_pos_iff_one_lt.mpr (show 1 < k by omega)
    rw [hk, cardFactors_mul (by omega) (by omega)] at h
    omega
  · rintro ⟨⟨hn2, hnc⟩, hex⟩
    by_contra h
    have hn3 : 3 ≤ cardFactors n := by have := omega_ge_two hn2 hnc; omega
    obtain ⟨p, m, hp, hnm, hminp⟩ := split_min hn2
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    have hpm := cardFactors_mul hp.ne_zero hm0
    have hp1 := cardFactors_eq_one_iff_prime.mpr hp
    rw [← hnm] at hpm
    have hm2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors m by omega)
    obtain ⟨q, k, hq, hmk, hminq⟩ := split_min hm2
    have hk0 : k ≠ 0 := by rintro rfl; simp_all
    have hqk := cardFactors_mul hq.ne_zero hk0
    have hq1 := cardFactors_eq_one_iff_prime.mpr hq
    rw [← hmk] at hqk
    have hk2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors k by omega)
    have hprod : n = p*q*k := by rw [hnm, hmk, Nat.mul_assoc]
    have hqle : q ≤ k := hminq k hk2 ⟨q, by rw [hmk, Nat.mul_comm q k]⟩
    have hple : p ≤ k := hminp k hk2 ⟨p*q, by rw [hprod, Nat.mul_comm (p*q) k]⟩
    have hsmall : p*q ≤ 4096 := by
      have hc : (p*q)^3 ≤ n^2 := calc
        (p*q)^3 = (p*q)^2*(p*q) := by ring
        _ ≤ (p*q)^2*(k*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hple hqle)
        _ = n^2 := by rw [hprod]; ring
      by_contra! hl
      have hh := Nat.pow_le_pow_left (show 4096 ≤ p*q by omega) 3
      have hh' := Nat.pow_le_pow_left (show n ≤ 262143 by omega) 2
      omega
    have hd2 : 2 ≤ p*q := calc
      2 ≤ p := hp.two_le
      _ ≤ p*q := Nat.le_mul_of_pos_right _ hq.pos
    have hdomega := cardFactors_mul hp.ne_zero hq.ne_zero
    have hdc : ¬ (p*q).Prime := by
      intro hc
      have := cardFactors_eq_one_iff_prime.mpr hc
      omega
    have hlt : p*q < n := by
      calc
        p*q = p*q*1 := by simp
        _ < p*q*k := Nat.mul_lt_mul_of_pos_left hk2 (by omega)
        _ = n := hprod.symm
    exact hex ⟨p*q, hd2, hsmall, hdc, hlt, k, hprod⟩

end A347259Cert

namespace A347259Sieve

open A347259Cert

def compositeMask (w : ℕ) := collect w (fun t => decide (2 ≤ t)) 9 1
def heavyMask (w : ℕ) := collect w (fun t => decide (2 ≤ t) && !primeFlag t) 12 1

def calcPrime (d : ℕ) :=
  (((2^(2^d)-1) ^^^ compositeMask (2^d)) >>> 2) <<< 2

def calcSemi (d : ℕ) :=
  let w := 2*(2^d)
  reverseOdds d (compositeMask w &&& ((2^w-1) ^^^ heavyMask w))

end A347259Sieve

namespace A347259Sieve

open A347259Cert


theorem composite_bits {n w : ℕ} (hl : n<w) (hw : w≤262144) :
    (compositeMask w).testBit n=true ↔ 2≤n ∧ ¬n.Prime := by
  rw [compositeMask,collect_bits hl _ _ _ (by decide)]
  have hp := prime_iff_no_small (n := n) (by omega)
  simp only [decide_eq_true_eq] at *
  constructor
  · rintro ⟨t,ht,hu,h2,hn,hd⟩
    refine ⟨by omega,fun p => (hp.mp p).2 ⟨t,h2,by omega,hn,hd⟩⟩
  · rintro ⟨hn,hp'⟩
    by_contra! h
    apply hp' (hp.mpr ⟨hn,?_⟩)
    rintro ⟨t,h2,hu,hn',hd⟩
    exact (h t (by omega) (by omega) h2 hn') hd

theorem heavy_bits {n w : ℕ} (hl : n<w) :
    (heavyMask w).testBit n=true ↔ ∃ d : ℕ, 2≤d ∧ d≤4096 ∧ ¬d.Prime ∧ d<n ∧ d∣n := by
  rw [heavyMask,collect_bits hl _ _ _ (by decide)]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨t,h1,hu,⟨h2,hp⟩,ht,hd⟩
    exact ⟨t,h2,by omega,fun p => hp ((primeFlag_iff t).mpr p),ht,hd⟩
  · rintro ⟨t,h2,hu,hp,ht,hd⟩
    exact ⟨t,by omega,by omega,⟨h2,fun p => hp ((primeFlag_iff t).mp p)⟩,ht,hd⟩


theorem calcPrime_bits {d i : ℕ} (hi : i<2^d) (hw : 2^d≤262144) :
    (calcPrime d).testBit i=true ↔ i.Prime := by
  rw [calcPrime,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  by_cases h2 : (2 ≤ i)
  · rw [show 2+(i-2)=i by omega,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    have hc := composite_bits hi hw
    cases h : (compositeMask (2^d)).testBit i <;> simp_all
  · simp only [h2,false_and,false_iff]
    exact fun hp => h2 hp.two_le

theorem calcSemi_bits {d k : ℕ} (hk : k≤2^d-1) (hw : 2*2^d≤262144) :
    (calcSemi d).testBit (2^d-1-k)=true ↔ ArithmeticFunction.cardFactors (2*k+1)=2 := by
  have pos : 0 < (2:ℕ)^d := by positivity
  have hn : 2*k+1 < 2*2^d := by omega
  rw [calcSemi,reverseOdds_bit _ _ _ (by omega),show 2^d-1-(2^d-1-k)=k by omega,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    composite_bits hn hw,semiprime_iff_no_small_composite (n := 2*k+1) (by omega)]
  have hh := heavy_bits hn
  cases h : (heavyMask (2*2^d)).testBit (2*k+1) <;> simp_all

end A347259Sieve

namespace A347259Cert.DirectInterval2701

open OMA.S_oeis_a347259

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4194304

private def pr : ℕ := 0x808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a20000000200008008800020000200800008020020208008000020000008000820200000808200008020000800200820000000808220008020200000008800028200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a00808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020008000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a20000a00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820008000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a20200200828020800800000028200020800008800008220000800000200200808800000008020008200808028000008800000000800800208000008200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a00028000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028000a00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def rev : ℕ := 0x928d0d8a237015ca385889c0ebe061a4c01d7a1d9604a4a1c5784236038aaa971b999227320412c09071b9d4ac48ac546b953814cc0b10b68ac2535a24ac54042d1c4b8061583ee33883574440d3b582240e0adf64c5fae580280aaa00a6a19a04e88b040119cd219bc15a15492e860f50e27ce88047925d8f83d8b9020618bc41a013835006736b3589c702a911640c7d9009c80141246c4b331dda6f02881dea6165170ce22080280c3143864c01f151a1560a2618cf27122b5c328755299a27f4a1657c8212b3114d903ab970a210a3828dc2c9653434089a988c0190c8465c40259e2e15305c8096440ad12c873a84e84672081a2bc2f920801b6132050ba7813904c36e12142180e1b556f8631918ec9278654a27118e100fa0d0ec2c9a47830642b06ba11e626ca1044667dbd48e485410404446a290868a29b10f8905cb24ea91592700add62124969c4abd4920c402c116a82a82c027a0905c3cfc7a2015200548cc44db68294900a13008064b383a51ecd3baad188c492b016710487986f818049e8640c980906660049ccd513b61d4072db453e030016c2eb3588152408520c53a1a043b8e05502819e28816b08024254891aa635896c1e473ea3c7078091c8d2bb0d11950706d2c52e9755b219043229041044400a8bc7a173110083488cd06e745964560d71005d2c806029ceb36235c3cbd3418818ff2b020ead21401ce4120624976d316111de80082c996dd710c0ba9454865a0b06e80440b21113132a168a80044c19ac56e914c800b2260d1a1383b48a5dc41641850a8492e1a550186c81904e605a41c0402c0209a2e25910aee8291c842955d8543481408fc680b0a040921a083d0a81d0ba8dfec16788990ae082bc90c21616492e330828304c45100f0d472afdb04b4018cb81342b5ca2f4148902e923ba0c8e9037260d08b6f01cc03a03a598c110d8a130bf34860888c7d01834a107a5d9c5a09160c636013ac364e70aa4248a7a32046886e8dda23144131d65f0430c0cb2778e0da00420c5a09a2696080c27012ccab3113f43e400416c580c6d928d2e100195385b03029b42e150c114863280424c6003442417013845a43532644c8959adca06c491c172c50080c824a0a3204e5034a78b88934a60a2a0199615412338693454232c8e4f8411656a491432538d736ac42458213f1b4040380024e8268588ed065a30024833185de8e4f821f039042a0b63b4ca007c5f1cb44b03b6b244b202439d4f0e408258641a6626c94080187c34e914104529b23110102a08b94d0222b9188276382209c4e67bc54a19131099271211a50c906833076200029908154a0402649612a84219472a08cca5481d261420240aaaf7980012487080562f62930464b21d364989234b601ee001a04a2481dac4e0392203c5c9367878dc156124524a13388d20497e2859036463e8b2432117188857d351a0eb2da0802936ea0082b406af8e8131810508dd1581180e278a2c028672a7c369b00b441ca24e00146221933088110a9e14e941c8d4a0776192176b2413081ee84cae1849e6912c8402158a000990f0e020913435c08a17520c2c944210148c350344c6562199184320b14128cb11a0d148a371e53cde5ca1996090e10cc6213e97cb6b12cbb004e938bc9f05526948542467b7508583c87900904d3193c494484c7a9808138401640081201349864d04e49365be7c490a05c0f3020c3431433618c1140b70864931890161c4702cca935a015a0b044334c24161941ec53288910666048ad22034f89dc08508069e6325ab0c3e4b019e108aa10b0d964265ad43226621a1422a0e87870023d381be110a1a894962003910b86d909b0b01492cf0260492516ea2b2002006258807000073d42852359310e381c86820d128188a254449d026d544a9184083a220908c68021048f41b2d0e8d24028e2d16c0a8684165b7140fd01ac49c985928dc6cd10890942c2111470ab16029aa726481490c92e1c076084d1114085020a4aae948a70087941331b69f52a05064825070f2c965228f2635834dd211102052a5412acc804075acc807043174c0015a2400c804d16986850524058960c02000314505c281918a48c2f735a3c94637488982c005aa8b405631c48c8b0aa6592c62cb9c82a75d9c916824f25452d222a9d46180f831a0056d9640697418e5c40e613908450691089879578090ca10c87cba0a6c04402c97d80146172214168220c3009cc31595122885216876436339526050a82d24e018159649639aa00c5d66324981671980421d41905a83168924aa600d2b1866157940f058761c1b2106691080400116c8e453105524686008cfa0b2026c8265072f8a08139209cec76da8c9e1b6830908182335432d06ba5476094633846d874310acc02eba5668974380143c40020c2c001238e8c93184884a0270e8305e321582090610e9e64b0a8753a005d3bd02741a96d82da32381f02264989c2d04e00c401818080386048264a41268288b41c40318882a5f14c0cd465a31b24017920f0ce4db011234480503c6139b08266c28918a8ea043a8189465338d6f8253a04c1a4bb051ea029b749848602ec4a9a35158a0006fb14b21208a4990f54cb2434021214192105889924700989d8e300b909a2d071af0b6730b184d0c635064641b4d28910a9442048ef2598c5187548109c05036a08449d249f9d22249a50305f01a0824a04390004c0209b872c00195d6aa144a7586f1041d814842c844fa0b61b2422ba2a340244a70b3476635c22c383923969b89c4e18090890218922d8138209cc4388a11614489201a085c03004b304021941a4a2119071310b0ba0021ac55a886305db0ca280015e4239358a4d8190859804249c8045064181b2096e025c88a1aa498ee83c10c840412b242c9061a75102c44ad546930401c10001426d86ca631c9084450921f0a82222c1ccb0207d62d70592424e50996966814a06846bb0528980322c0348c784424498f9480e44a070620524f14e828864a12920844324388888d7ca6936057092866496116160db2c239d09d213b000195282d1e0b42b4832822d0006ae31896446a310055b8a70f004b090461ac24db2b20de66950b249a73512b4848c0ab40689174aa42000063c8349309311ca5e01a28b4364c12c805c312dc46394c12cb47350110e81308148a00a30acd18996c1880035688d4a02214970661408a11000829bc97090078c1169a45219ea1a6204854073893416561116118042996066724e2a950214711000a80c3b42a4669201f09f4bb5c84ce0d0b888c06433dc6fa508e000bb6c84d509e6f244f41c241419a206c9510a820407c922362b6c64c112a5d96dd4c31026c20130c90441d888382212ac8a61a5420852390e1108eb260361dea720845a206141c9e01206264100128b1d8c701d800e06941324a8a06a9a88a4f46a84945828265ea8a74048449d642a4ac5908064188c45a14741b2a0854e4069869a4a20823430025794c085c5c105b61c60a85662978a14b6b8288a9200e4c9e0a0d741848e6984212d524a0a3312400701a1a8d66880156186535806a627395d6811a84d7c0d2114000205b0c936885c93c10290b36896987aa00528165aa81005132a1124a172c4468724095125820a682c2220b480408328405a9a4031152c908bc560114300cd8732082938920894900802301042382191cc2586015932b3610718250440a4488861145840548b3920eb042604cb9498359a082994874416cad424966e3cd8c2b0a914127e2da5c828b22324f2092794504b30105c4622539516aca05b4106240134d32d8719d1d2784c23040015d00d18922c38ca0075c1a88e0c552e060214fbc5bc690881986517807d38a1289840a982099d062223aa0408b4416498550c385aa3a3880550c827008a2da0527dd0910e868001934a1486df312c81a41718c10615451a94e125996850437180c18470a941265e091e0729d052488ab27e03104ad248ad1cde421294ed941b70162508939d0230a80ce6911da440e890a8e40a5a5d8a9768005a18600b02a4c84f064b3420624a220f48a3a840929c0302d9c1874868dc654da7c1cf32b0a192414880400d3479f4ec5918348c0285d1241a601c8a1601f27b6010000c369284264a50442e05b140cd42798120c60190c14216c29d120902169f4610d22d249f4c029b48632195c68a220a5e2a30e16190e84c0f5164860224300807a98d0532832c60e05b36c901c10801ac044d241028279a0db279440393840152497ec501a390601640242acd158ad72910a3d820034131552211422c90120a86d7091010e9608507a3ca0894c2010aa2418cc94af2000068dc3004cc45a0d098886a00900860f4c250bcc8230a4a21149a842258242a5b0fa5f2648a8065a4024222b88de08b3a30c865c431ec5432643013858290941a0f4116c288b14bdcf0c40721d24400d154164a383c12c501c3cc124c0086492200aa44a06936160a8e60c12922294602512c62900c108b480b888034491d507059251b4230306c20476a3b84414643054a9b231450ed72120838e1559817a574895482222022d2e0267b218054148f0944a7704174da06884068165a084cd83436d48d90c0450c1f0c109544e602d980072914892721a049023044125acca3b0458cc0660010007459a592705a360fc44258a434113a021888e1ca9c32510d318225b0886858b6688dd14c25d925d04d6ca01903422391106835301040445a19a0a0230640ac463079f41049abc428a5c34092bd05b118c7c48248725151b4046016618cbe1b08b38400159225ae9742180ae1c54a49b6c42583ca06944139fc8961290049c2110100486fa84424a00109568a2405100112ca1810606a14d9a4815300f0b0091c8346855a19a68a3c0610e46541e124182104500a8082690cc838b40b68204884342717a0820c0413ac3039040500c002ca04545610b241461149081a9828319c6642b000845a01a0dc4810c1d0b25339a8c26827684830516f1d50c1246310820c458c028470880952511591d222a45a3c860b04121b418312f01a2b400a4008e16bf4f4142700842a33a118384704b3c3c8249849bc1016b0d52a0492ec446908b118ed629261921004064908a1416084550a900ce921d81ca2214c08520ee221e526dd04004520c003500e02641454e9810a55bc9105100cad928800623b2324d46433d248ca9b143e4942c789451c41369108098430a426fb27041b2160c0758c0635ac8705842b94321f45934f2f968b4440420828024666c844f0181c37196994a12c6010002611c3b34130a8957b828725344350e6f32628994db0a365588b0920912033a3a4028868a9c02046813816213a22108824136494cd0b949281a4caed14ac4d140a02828260e45a31a0ca80073a2d8848271dde62b402b0a20b3c06d16276c92112012d948548c4c90870680b22878f309a61745625aa1aa89033e416003e240809f20095fab24726000d124a9d8e836d061e01b301c030542500928383c2302c06640812ee4082240ac210ac120484612480c215a500c412da09144f5f9853440351a882912d969ece102a1966620d8ec80cc6884422d801a8cb60e0fb991a724da754e0e6010034c03a9c9d0c6611b88275043f546c80116c067625275821c05bc822c010200d09a0a829d84a6e219846158a441c81638c010c45ca4d366440889283222305c0131420100392d14556c522801a2876136074490e8119ad114a60aa381b960b85002ae4d6ab4c2b994595f0280c4739064a8163bb091a100d130f2016116914493506114b029ac0946d7708828922f280000944b49a4721512034ef2101414601030142c344164c0cd6293822c850905cc9100130b02128a211a4136a18b40b230b88448200490291588b132893b0881c022835ca6b141aac78011d93072f22c0b086e06816962c64ebc894cb0b3c856c020129028a70a95163b50b28128a143c020d42486d507a44a684a0914268b08f651a90c1e50398b42468870ca612e860c2230d9a5148179b208e0b2220c22210397db2587cb517ec5251481c83408612a0a25915006841395e04b02168c63850285a6913812968180812c04a040005764b6614106e24d885069e44121304600b552098041ac681254238ceb14d25d320e678a852004b0f0c2016500c20e01a81c96b40502c84420302920d1761e544944b118001014a00e081190c828266c84502966503d56786a03c8a825f87116540c241824838029185518308c20e4b0489a705184d8e156005d84a814b8d08846b3dc561c0837d440b2e10014476809084437d98422804a27480604aae0a2996d068d4800904080801434170d40580886282db9418c96e14d96b1198bd92824b0a5a20201b5d460c01209be4110b1130691c12118b9203499a0b6486862d1680e812290f32d8282248ed84a13808da84c0da5124c045011304a5d0408c720897900c46e90964113496400942e2a48a1941239b45720b200c1b360a0909a42b205008023e14c5a58b0990001426da26d1994d16464134040894390d429106131626820b648c5e680ecc849061182692211241a583181818ab1481112484194d920a562d9069e48040ae6a1cb3832203932102aa69a496a1007a01a2794e87c42ab1e86526c2201608490693e8140670b61320c6430ccce15006d7e140827822cf261e4161c243ac60306c915807a4513002d2519540858028ada89b0082066b461224ae8860a4042a4400609c846d04962400a00840f1403d10e7a26029908d6d07484423a2c4065630a55969521b1802432d0452c9100a8888752786d360b51844e28c650894023502418e464812daa9331064fa4a121a486c14191044521597dc618249e48a8a78a642e582028cd0312f00560720795890150c8a8068206b0d705c393495003610451c0248218e01139a2590617d004120348280c28d4236c80183816c48e01c8f0b4ec11a81484440048a62a6d84c50b224b29465078374320e0786554827680890fc2509090b1403085021212243c6e4b96104815c3a0e4110008066012e02c985b490d4084c70b64b810033d9a4020f12124704c06186990c0e000237d90908406800502ac459150c1a67350e8d029a8d800201804628444849901e4ab2d301228811862441b48ac6031829425469068867d6682880095030802b66109532a24996912013782c120b0c3c4e0db0286196a319805801e2d84868955494c225a65330c8203330138ba1da8516664a0e060872a9cd24d167180a049001483c433521984907a14526d17728c741526220906b04a31c2132c980bc2b64004ae1e04a19008c6e22dca101210d9a50641009260090e896183624c949e640c91a1178144125224a6124193b8a142d76c0d190a24122c20115706900c9251698e4e603845c0809b5064390722124f248b188089349e5001f19120a00d10a9c10bb2409d0e4b4e9549830488f59c604d18ce69656a5110db2f00942614a04d180640221206642a05289804050d0890e3115489499118891250898ee80f96da0507ca14a65c2a355845910108e6c3681aca249403057016562a9c2810c06da8230983930510183510536c8c4f88f003a9f6130e01888900aa0dc4e400014a0b0681a02e0264118b61347904f0e14a8680078502811e4b089cd04d366bd4363d2c284007b751780e0b31a219296299ac02d81500d22836f0ac641b2800134f6313191c894220138884111c624d618692631121651800280410093708e596907010d50354c04c265b108203812211a4948c14009ac08268a1c22f4100136520cb50c6a94d0042c5b02b2090932b81c0080002b582801422906b1288c002332426868476b35ce62908810ee586c341760608070ac4a743810e032f80c24dc29931ae101e82026423ca4888872f9a11452342cd34832234400823aa409e510916d3a220910df0c001090a05b400b1c2c15197520460d0c486ce5292ca29464168561000345b4034fa590a840403992637110de01c22ac9e61a42068101109919ac5a11870104000289629609050a2f5642942c907f2284610319091063602200a06501500299412e470606c80116c3300a59246221090ad20b81c2424041a0a69200325da0360aa1a8762a000b2845703c42c00d10d9e7b0e85c163e11ae9bc293912c82c00438914b62a9107642440709690040e4382f7d04900d80534930900c82c20505c830424609b4130241c344bc1813280b6980e110b6394800552a00026d3c5a218c8421e230a0901b4e8200c0b08a055e6c2081020302086d688a29364c27241161e0020412182b4052c582c5011a91ad948088309108821905b4435108da5007104ab090c166992da953699251c0c8b050850be84251c4901313b64304a3682814204091ca6a15e10d0ed339a48848438901180431848829821b2958ab51264d8b100b11a48d433e4dc077c820328f4c2d5a2723884dce5b600091c5a033083ad60e38db001003b0425b013404a9e5c2e1be820d18d4a0110a24e4c806234868841168263334a41a80c3b16910c041b58341861b802e3b10319e8016182102bf228c892186d95c80c12e12c1601523353412741b5144110a404880232a4c22b4413484fa15a18801435000827e41181b8526d98d50b824204244a7fa49c213080d4a2a0478802e9a02264b0010fb2424122520006bc01350306375329c8922799550294c86d6683060418c0759b60a8824590c341c3431036b24301880e005108e4dc1c145ae43011c864dd58b94b2272c11cc8fb78914c2610d24182482a92c32430200cd446003080c4b7ab10046e31809a0a0389095c50610b08208041a1442a03b2c04cf3504880f10938c9c8c55064a0050730522d82403c10024918080e40b129140e1402d14110830d0048043680e7e4c33518897b0603a810a80ca212093b0c4904e16d969b702f11c16011a9001e72340f43a02360e65107b08c0a729b54b4026d2c5208a35a50b0e84d10de602728680a7a09894b07743004a4cc07b1124906036096e276b2d18a211929306a60948ea020008442624b33426220cb0844872c8e42a8b73281020270920064962168aa4261b65c86425a2106aa78ba8000d40005402149141ba0a50300dad849870248b2026820936e8ad32d8441f48a5218b08488404bc9883038049404874974f0a90098814110cb4964832d03108986d04daa0448bcd043f682a93213432752a61048a43496288e0901355304c09c433490c3048038126d0081c90912110438ca453d802872fad1503844041108e301200424380ac329c0096da25165040a0d16e93510500d30120c369b24781221988c4296d1a0b008483317ec56516834fa1f96c3a924f83592b24c20cca100e9090c1855b418262212e0428d0ab48d6ea06295d0d8643198282258302886652ac2204499d4a20a403a454504e069d00a050410aab21969640641979a094212e502e21c01d92c8100a1885c02029245957804e61a24830802a5092430d12d96184962402c3c04209f8443108831e6184810d88a50d015a668632ed2c5802b84b43a4a0002242300301e0170a68b4b2708a89a1e65a15e4d52cb652c0159140523261b958aac6d969605119008c6884aa4044010721820fb048f4b41d03ba5de88029c5a600281100a88602589ed0310d1b0824a064d29e5084830d10a02cd45908035b8594d3a0a0db0b0041c4935b54122520001c22b0c34d08da1c004a4cd14a4402586c294c44c41b0dc84b6c0104a46250a132c95820454400e040009c22901a639258499e8735019ace874804420e40b99269c0fbf8a8d81ab0886b268b8c84c4400a9624e270480000248b11ac00081000494514128db2886532421f80806682539d161963141943b18a7c96a82f861708d4d88034c16020d021826939ba2165921182c511482c136102486316e11006401c1498e190132c804e6e025b2482115872084bb05f63310310705201084a62b57944004015061d01c2a9292c714897864f711905a4f020a68b80d4c204c6c30430522da2b044006471a94a6c80d94802d93130cb0112480180694d038c4b54c8040004250a46c800d01082310ca9980997733020d23128138b4688a1424e25a9d04010e22d24aa4290c98c300318328d239011eda313acf641449a0303a48931ce981922036572a1680a8465004445860300886064940c8b36884430086e021425f238c0f6230c1118e080cb197a020121830a3638205297202f1c4a40da89029161b0412931023c900658a8104597212814a14f2f4b0a920b591017080850443678ec9e1078240a05b4002d8e7b12809d0816981510e1410a8d48b30964a2820b269a8f14a021024b2c8a13e6922804828303a51b6630a21d261018b21f01624aac82e346941164a7db91243c4f84064eb10011ac300c211b0c228104e0d440201f09328a812a333802132555024080325f029b08a47041a6024e3190ada4ab4d882e04920b4fd60ba4669d28930501a6821420c922951420158820b482112ac408308040020865804107a46818529361a0c98010d96d06d102998e0004c0080a592e84808f034880b88922120c8420616c10ba45224c27b0ab1596d720169181b1b025060a251089040019147ac950b01805160180b4aa229a8280a493aca007613390e295500944ec1482c8c036f88cb29447041864167015aa1015801c29334205120f690452ad7278081460662e9664b00150d41104320a08d1d841b8033201534060030c48a1188614e12158589ce508080b0de62a15045d0c3088e8308120b4015581536e939825b008303d880234c2f43608490401c003826d8c8a02a4928d0453c5c62460b44bc731c2409081450a02204309e06ecd71be9008c6e8a5a8021c009d4e901840048107b0ce04604a0810a6480ad405368a28c285718649643098a86cca2a82410e02303846280b041b660299559e9e7a02166401a20ca430082146e284d320888a0583ca0b6050e1c2d87890814892d38dac4308051000e4dbd83cc47830d601877389026108801e4ca4ca2c5a0a3d8e1284a0c0c50ace6417136a168378885902b558a274000c96045d1acae1c1288cc6184e3a40c1954909928014361104250228c84420b1c969a40381021165264589e2c8059e991128d72d43e05cb2234e160d06046141a07214b00ae845410d00105911494646d0198eea008489609008b99093090e574dd06105440d6e3218802708252a031d085b053100644ad2421e404c36811004634d91132913120582610a10014842523c10442e021b2e34583c80514023510eb413c13a880d04c56242cbc9141a08300a49b20a69b428722ac3840080c8a295000a0625a01200c670083c5101a34b29169816000249009a3d685b668392225311252e0f6506dd88051b5186924828c244243a58d0db29804b6152a944a44f53990c20d45204049864128064b3184c2e830812468c300249e08020919866847968c894181018e2b5c1283444343fc205d6025c0c9a42a41206708b3024290b0a87e924486c14ba28a880c127ca09482200250a4110804140162a0fc562c20834864304305021921845242351064184973130a0934d045c4400c868024c3da2002d3040ac9a5d398c486eb28990f62171140b840018e5b8406d009209c17164e6cd2f0a860426c3408c3a040dd306b2032444c831a204418099f8c04010b342656099ccb44a261e13a1a401a4b66947110801851955a2716cae18007230e5980b223ac14884301932586494012d0550541418780e500134d845202e478a06c0205000c4106c99da4285004434024484c52c00e00da83248b48428718920384357920f0dc73109301501229c25918245a8431c04c0cde4a84424402c025140c08281d46a081281c5230215320579b044248002d4162b01171201206369c680290882c8f55b41288464889204964804625862b70a8a125881204804b04248436180d28c64b1c823054a6434a119b28308225925229a22850e0396d8c48c105c26086c3209140ec8218285c9a10144f0c02c9b1286a04348b0c010a701e1509305889033a801021651042cd83d274829941a7100f50f14892913589402ca6736d50537e920a2506093524412a14d2e5b60048003542180461107258021d288cc08a32998d84520135c06b16287532023222874d245a80b0850e1e872c04a06496b5460acb42a0da6c8a3004a400c781126558582c3009482021c848513ba2904885825138111882060103590006e00131d96004ca19905845025a4c618a6c305f4020d12152ca81685844841146119a408061421a9f41d43ab406970102d328a5c90c00a10c01004001092dbc0064018b4210e03ce2295911020d22c9a48235099c020127c8b4245922244ea4b4e02cc6d3080cc30c12094598dd54ac4420e0f814226a4c3213e1c2597904aa0e825705b4a21902a94917048930d96dd4832d1f814747492510d552a24041221a4d4cd84e33914a549ac18200140c4264464355201f0c00c20684627cb492588803c7b401a952ce7916006800d245c4a37ca4996070002db09c6b0482ac32021d0075682e8020a008781a582d28c980650b0916c83890c14a823a01884b66240c693281a014ad6904402c65092cc48b2c8e1927a6831080b73d82190523d04452420ea4c662502080c4c1480089e30109d502d9402ac1819610786488600e0a8e24d06990f448210b20c1722000182d14c96d049099941803971d230090f9a8400b86074d656924344002349ec1b1636c8c4c01b05acda4904430432108046990d15090c3522053a54243a130643d9e180962d011809d00928006a108317a52043a5340339060e8dc00048c6bc071c4142264248068331030248a16b48b0564d0c93409643d98c4b410608a7728a28162d402095a9661a58c65909be4283201858c64029ac40483490c1fa97402d4a0380d820841928854bc11158011c066300d8048661d1020d0110c50024a800306b050d1ac1359064141906af01447022a0a2684226008c03122c92221596d189220101b42c0f269ec284c831908065209342d4302512191a10052910ea9526501003c063238910a02227980780860aa5f22b60349c2c22020d82712d23dba732910c32c032968f00267080049847a68461c18171b4122b1a936564218024934138042f205a29d40a45894900241908a0060390970120b14018681a301044b091352c2e2a804144264a8c0491228e8241b073000c4301824989b2d9ec000814224f0084621c70db1c04086010191896cd62901e20e0d8c46003642959649142612e0c6100400a3383415ac201270d4056c32d220106b019c326dadc947269a69000069214044109abc601026019a6144016592871b8ac160624b54842d4810966e8493691c7a0424c38490096d604b321b402066522c84b04c825a0f0309d988b053048c6d071a6060ad0bb2804710e87dc08029085b07b08281b00c79040f0a84a23036412633c04632d88010442b8e5980364a4c56362c261200819b0102a44c86d388034a882215451d890a04121528427712914023c181889c2cb007452110500412099f5c6db66b29808720a14ac590c8292c966cbd8105601825323041a04507b292059cc729881224f17b1c30562806182e820a1880d43c2cc0cc02016d68891124d4246299208219401405ec52c88598e048001020820040429069839e6d22080132560007520ea5c309e2ca33041c0856ebe51a384096084c445a4888612780d029a642a474c84d281e2511702952b0141003a4859b4c660346000b41063070665a05b188602288d00691072e452da3e808b0e024229445b23a311eb130a55a6c0661c412d60526c260927384204210a14a6f61c93424c51822d50094419d201d282b1b04310150c40029a2020252b10132102809136244180ca8ca100659e3221324324f4200d205f592048694662889a5a6da5456cb18008905a633453203239c816184a868a00012201001c61a20142c1d8445a5c4b81ce0f14597c401145360c0083c8c590c15a265ba4a4404520a30c93940790e129825338884b2ba2d028e01414a29a2450b2a9ee814085038206c3c406b94232c821a618c0620e201b992c24035c86cf2d8e596594898418407524d268d2d0710a4a43341a8a34815110866112402570c0288008280a9800a7181024a91510094732b88d181101bed06954f984620320860ca847129994ca180e1608a613102059658104e714d87164db600d008c9221a512945e348908c2812450611314d84fb258080a9c2a921228005158c0df06241360202a08923135a8c08012b84804022491ce2012d9e524825803144ca01349bc0a1b02d82525087d36a04d2599e632c20c52970403d804a45145fa1c1ca00743a4da0c866058a14a6a20cb619812408ec08810406010c50633d4e115c8001a5d68a85a68341925188949b4840d0202ddd82b0782914835c050844a4a8692c8825344042d6d000e6501414cb46224a5db4e04d008f01010ba500884c368b8833c8648ec50009036e50a92c14c032b81400628884e0104f858c4521d805104908be180120dac8d660460504cea1097c18472c86116a801264e09c761458285023b5361b7c84022b809b6d3c0335bc4509a68921a46c6ca3d24d06822dc4a1108b4b007219ad2ed04535004900b2e08c526cb18366429a6510d132920e6504f99c365b2492808514626d145a30224925a0a14162c74e04456852112072422aa140e0074065284e33364e09013a18b2786a0bc16220502920dc0d844302052a442c0a24b1054094000da8a306009c06325910b0ad4ca600ccc40084808b0bb18ac2100a0104f530a343842490c1201625a05f2426d190648b139404c1e6401100b2310e0364267150f4b82402012c828279c2e3402a500cf3110cc25d2d9859033643a13838503003ac95128526a6059c514401226820054c1c10e123aa25b8e00503d10412996c5a0300ad4308107938a6b050874800339225aa032010884dc6028982406233c30b804845302540a2130421222d0c584c0cc72842c12902090cb14401d7d0402cd866849f2460495c40e942084425b6702190113c1718eee659a146d82d31010e9221310a4a6c1496290001b10058791c0948b22ac0820905910c45b4216086107424088b1480c45084559e1d443203250a095232d064c2496098e70920868c064a7042e94608942125fa110a4920865a6b849929304009950628c69028445a448080ea7691c1b4ef499a9185d490c984bc4c89586432103064c12192520fa6480da25e46030a6180b830ac902486d48d11990504a248101120c301640630023342ac30724012b230050005939bc01841401d4a4524002910114220802104582884134d125504f342dcc01f6100c5272401498a2a008a036e019a086c9a7725184582d39486ea10274ba51302498887229e832d01035922304722c90f348a5036276c9d8828f0f8e8020a22148c68769b20061044a05a49810b5484ea1ba0c70ce049c440b00e22c6851448214ca074a4c18666802d124441350740025200081229b5140620d9751681440400a95341d00011092a90cb9738412251382800c426d0c9e41066385d090291c48ac146054004501804a2d76880014100610d823003a2802184c04dc487241011269183400c8a3002414e02c350d4c074271c6132500d3489700806a421a98932022a03d9a505ca21722428909904a6996452c54286896892d0c5ca502a249829639a41b4931c82d1a1c22260c69245339a0f04c85020931992508c0259e5d21c29844968061b3d50031d240f66148284a04b09841a44204034109d0f28146e302a14826e088d5840b0a06070d202b0094a26203464420d1307e113d188064d0c9442a18782240089411248a101102c30372029830ce3f8c9169d06a49509c4034416504096c42e140a211c2a609eda8c62cb01b49008ba808004420c540d0cb71803d40220400868920120b2528da4310b00096d931a510648459ed280768809a44a012980e68242510cda050f51681089ac665e0422024840524d22bb563650e221016c186922a2426c1422e1f0a44c24016724434988c41082d8c38519cc08c669085d08d2680430bb00351084564a41322b19a20808a15a008611691552a012837808000827d20f80302130012091830082e051800315101c46909ad88c2224ac028146036c20616e010e4034b900c48a09a8484422b321e88e3784894016938cb6c93280874b1140a006540080010186d26de692690097c784eb000ea9290613a6b01109068006308101620149c66144a6d8211040a01c14113cc80dc78289224141b1dac0070049ac122593ca0e911be4169f0898150302da588a1a4814d9ef021b70b0c208ba9181347b24d60700059860a06209440201b8c389a6080d2a9838b1446014d100c0284596140a601aa0208049028ec88131d4a64821321349b5ab298490442e1288c4e901a28e6a9446051230c4244074220b011083e020c8720402a9844040121c4a34486884d254c092048c4143614244989e00b89649d0322464105687d8057682d8b08143189a0426228156982e23dae120422164207883024430b9690096690b4a224261c1c2093090502ff052ac1e68008216a170321c04f14784de22000969561b1da1136ce0b3cd560002049306500031c2f86892cb4180503188c70d904600a40119969b0820546136407884f0180e034047114d044862388a047008a9b2881c0299c422c86484ac78901a850210d8009101008e0394e37d924108a4c0621472c820023310894b30221916082934194c1388183080470e830834db08d2b8449d4809104a61080c0c98130dc44b41200121364e48a66320f8c10a900c01670a14188f6c14004983638d10382503804d0148592683498652cda098c9928b763684499492a8f60a0c20c06c71d20cb67a33849a80250100b03e0f36940004f000a2940d8652281189c418006499164d020210867027a4d048601894a468429e54648709ac1483462dc183a649649a931980d949203100224e089f1360146038029210265887249240020c7122d28d31982052534f238b8604883992272da21b4c30a14980de08a0c002728b01de280a0510e99442949c0b4e92064cd2801442c82f3a1c68304a5126a20839508c73a10c7c0945209040d41808e00250801960725041a8b93e1e8ae40240e416842130808c144864c0b72816092ea5188182087380074890524884111911d46b36d82018286908060134709910c94124446084c84850877c0cd202a4490434483924416a845b2520532220032913db14244004005145e07084b6b46c835d2e148164a89378a41b22365164f04c0f2812448413a8288b14b088e451125516c540a605800043e846040820dd4415524d085b34265a042403e4b24e71900d64424a70ae005e26098134924410a87106c648a19109321d2d1dd022905b5cba1425224108b67aa118cb679b090320813864db288080a920c27d1405201a9668c79320e0380db20223b40128d6cd209f506071100140da111d0140824195cc110e90d10e34401882640006d604060a85201100304ac2b54029868464329b6e803140681a75891d48022155a40305a5556de14985807b488c50e44408ed12a14b04d4c0150224c26225aa186690d1000ec00924806ab2530c8a595d1688ccb780513069120cd00160611880056302d289b353699ad918004ac40291801ad93434cb4d0070d418730d251563025be11c0408240328a0b24d9254408318e416e164b2a925284a03f2000024db5088c9686050c486490ca0810e675aa90cdb2a14c82925402492b54180ca4000a821a48709a2410b2013042cc004118a2f10834c141b6c2100c250da288204310c4688831284200768988aa3049021966b6587c80c078b4418c264a29f26905808a841711208a69002e9a03c64b604095031508403223e9608302a60a0831ca9080596806c028262104a2242cb84e8fa58b1594a920801a8c3608e180090c34cf25d450819cd0562600612290308cd52002092484085102b02606526311f040181001140122c54ac9128854241d4606ab086a684084182510d940908d10205a01775065301368a85383214b486c006010508b30a945a2c4221a0d645401b148024436092106c2e0064030221325221a48f0ca05109b67060909804330a5406c910a4ca89665b1cb289091215801612084832408e10081441644452181fc64c10a06848184c83c86100c889847069a20dc501186812b86d84c0242022154886010e8b650468003850700c504206030828900ea347ad200b9196c8190a9a28c3714092a543229b06b19b10d2852504db02a28200524748015e2966eb24a652220201019591d4244704901024826b383628410ac4c132db20506d2d911a89a2890c501f2021906030d29824a95c0041273058980c1b2b80816c40e9c524ca67105821110979244f20321a09729344f4d94726446912834890280d821cadf118201c8b1210d881a51b44f6bd01a24e208330113245088f994293296808930320814a9091058c123520064c724260005342068c0c363be4d09602be082d04a34c10c740205b24f3500546de72a4c105863b14a45a01811242c18294380c030a5829049b9c246a083992ad01925c9c9211844a0ee629a412032b04096802f028d44a3a201a8d460045028c18a2124d040b09e2190ab28a4334f360828b1cbe588a462108a05075025120d2414c72425484096672081ca0c01d0a46298393c836bd43b000e591823502c155050388269bc118420b284c6aa681450c434aa248c301180db406308687a507b854304109200b8034994954e53926436036d2201a4116adc26080c290200b1a91900b30da04888725049a60d1124544114f205bc2904b48260121934a6e1000402200318f090cd20135726840b48141a3c025b8a12a005944c20a0810196813562f96580918776421990ec6f208d00a108c900332a2148e13652688ef90da2d90891004030c503840b4002d06d28ca3a8010a5414a5008e3093cc3cc6212147232298795493201103204158a080023a08c32827230c26b12ca85844145b4150713427512902192c200011a7422880910c20980433c0ad1408e0061018a248802668510041229a800424e241ee9f291c8980308a05121e7ca415218452510c4a0295d2a502986834421498854d1602e5c214681a5a6385825580f71090400103088988586196dc6ec480180cd91c148d0a20120126a8793080c896b960b6420522488e14430906340cac118c839980209e2008400584db0c8a2943b20525871a4c10430a820101c312ec90182308006504eb1026d81d0941040090611a9b2601d90a743828d6115cb1d4895283ad06aa05905b25c2020d222122118d4424b1318a1028221940c58a80969432364b612000f0185020820401730a4480f8440685241699d0a0c5431a5805126308467a342610e487994848014f36c840169a3922d248b01267005bc52c0c121246c51440c902342818c3e4a08a751200692583ca0608ec920638b1050590e189f22840248ba165c974b4584b124044320a442619641d9648850b58c0410024580c02a1c4b08209b58800900b34b60954028d4a428071b44c0d2015c17663a510a14803c2051708581694293682c08440e4d244411c8e6906a308444b722085e3045a21b0ba1592430c004124a03b04b20806a4bb01c27b752941204593209e9c46344200b002a94e4b74820d44b38ac034932b9c9d250261d12006240ec82234022116223da15a88530a6822893036450480131020401190188c805028a44e69b4d885651b2030194a22d3ea1561545c832d20994a22382126da04028a634012a5982a09160384d29201989052aed001b20804100102214a6592610198145c8dd009a440c9520942204a6016411804294c121346f409810a810828410c05a30cb0544ca25047202a64d6a81c0018c6202164025432844a684080480a82201541ca30432594f269920d8120528442b02810464810d2508691198400296701008a4c10164a00d4d20c1c8a1783d863220a65902d410c0a218692c5c2220912ca23215000dada4910524234c0c022146385d908c0fb2d06d95826952d01c01c800b04269264430200c4014eb8d128002a4840c078a4106c91a0e9f69a17a9480a06808d04d008a3808d3608e59c3b22028509447340a04a25249fa4b2e20994b048a0c9423323206acb20219f0dc2f00834631e81108943da4c1ca26c1081c4c5c908028563a40ac0b6c969d2f4291e5146c0a2cc0e5b422e8928d4127824300811de6035c945844b4e86d4082468c114d1081300a530da2c160f30a6116396814d401c03b44823846069f01323829528d44a8010006206982401c809829460b28ec496c0301cba3c281b0a70c9c002180d314d214441250c8a008708a002903118ab1820180807198034832a20da64a48068f2d0213610e5b1392112d2648cc36602f92940121e0749252649d096c440b616e8d0ab4cc00a0e10d2660409288e9c3082590412514c08c4680c0e20c2d920624b4594984532009db8a13c8e544c04a86ca0e82d831c6d24083814b73591100430e30870c97494c20000580c7e8b18861901269800323b2b9c0240807b2036196700094324a2490492350a53cff2322c921b513a8d6966906986c012925d45128a84941d4aa81300a1c81412e005350600870a7010a164ac880045e04c18820bbe1c2112018104496c268428011b2ca40325a48aa46418502227049400e1a1c1485695140358af54812816cc2cb1c22c3460b0fe5a08121808b25b44008a10a25509468948801e640b4407354b4548a344218888e61169e20316181265868328be6920360a439350a018c35a820300034360146928889065106339260220a658c2901b08145a5119dc6082a11de4ca4ab0ca2662093414ed0284028920b149f4210a101100255a70265d0d8709808088cdc0c04518022d80f164000359a40042660a6416e44010c4a930414864426f101c0180803822ea00a253608238840acb10090a240202a140d11235cec2909815a44d29101b00620bbc040d6d16d4e2030344b896401a0222d4814962c846801104069a0076d252a180c951492594de2088c228a69138348d2923d7c310390c582504a20906334bc022ce5c848a6ba4c8c12440489500ed1100343480130cc028b4e148c0296d36124922430cd8003d1ec8c99218050c004333c74ba0c8f4241040348d20748855929022148848e03001a49a0420106095181006e110a050ca6030a862512026400980d18188c154159842e4da251cb850b24608373ac010db02b29724b58100e08611229b4ca0a221301c6404c14600b811a681751081882213d000492292cca9e47361c6932309ca05a2804428747537514625e00d2ac041380660001a0526d804209129c698d5244e41b85080927910628802201d8b20701052832501018130636532923028002c3213242e0233b00e09335a4cbacc6116c12433424d84d92000160a2728409a633d3812c0b00960480165031b6360708130d242944d095388e4040d2016838d60c005161124a0808584d1406a2561064a08113881049b381c0d0b2002b0a45024919142364220040924185789b0b20574190880d8c180810888006c35db00918be474c923a4420d80a34dac300b211944e1c85094403d064908e00041261820104405908004ac6364ab48afe640c5128e099d0c219002258a090ea05a040640b010007082d969863270b2a526369d2ba069398ecd052a9302a7410c92560db0826d94c265f20b25b3048c12098036e014809405c50a6496ad40038226204b25800424a3c84d05e800200604148061c24b51e2122e901841058b21100c608c0360c60b3044830c88d00b24e3615290543e430c120a44549903ac0a68045189f45a6c84d14a0110d11a424104c70814d004868d262a54260040693a516c895226a4b0203c5a32b59b06026b4422634c20106410408c2c175fa00161865b9486916812dd45056869c2f16897130eb310a84606022c5020c4d1008c39512214cd13416400a10216cb05040a3020810826c80887e100964c3c281000c2804d2a8e7824c52b3413c4404b2616870810d3652e0649841488349bc0b20845a0d6e5117228a40309a25340527900a288003e524040b22c489a22201a4070003418c13004446981010530c40b395b6b31404c42c23c02498c00384820124c30870bc4111412a27c35018a1488cda0cb00229004c2380c7092049f9304244328f8d70103890410ca29389a658f09269461b004425526d06f008025045c710c11a90212309088698e1f6c148b787462258d518082f1a910ca5519826590d98d12b90b934121875004a66040041a01a10368c2422d248ea515207c0ea174a2c32082894140c322058b6d124098b6584000024cb25a2016a8071082c1e4899c90082434484895887508d109b250027503411e0d03901348c290a48a6220135e04609a04148203080f09622814324a6e2b0c6580f348884824335346c38b686a135c81420e00003da2a94d849549b592119c89591009a9b10959120a24399a80828321505b118ac38802b10c004b693f4a2990416c240300258a2563522894f12b128424042a45e4926f18d12e904b08b01035041900b350c00ad451b3424d8292042641058212c76081c0b06042a41f64a5c244c2830029180484493d42d72c26d342a403a5a24342981303c69134a6023b22814d9290f09a412130928127234c001161090c4026d871e2d314b8584df34984108e60b00b0296c02082
private def witnesses : ℕ := 0x1699eb32c592ded34f67aeb52dd8ea6c9db644bb43bd847acd9b6340b432dade2cb136aedb01ed9e6ac9f55c9bb3f458d56c8c76394b227d897eb20b6830b3b1d9df2bdc3630eb186d7f02bee36ae2b0f757af6baf35d01b12b58beebe6b66b6af61d879ebcfd62f5b015d7ddec603618db0e55834ec0c3607cb206583bac7a36004b0e957a52c32f64b8af7b574debf675c4ead1a56a82b4e761edaf4fd682abf555b6fad60d528eba055c23afcdd70e2bda75827aaad56f26b6635bdbadb9565b2ad1f5a8badf3d483ebd9357b5b08ad5a56a0a759aeaa0fd5b46be435a55ac07d5faeb0555900ab59d4d5aabe753b6aa4d569c6ac1953fbae38d5522a91f511da8bcd57b6b9ab54f5a9a8557fea8c95089a84654da2a4975422a976d4c0aac6b461ba493d5736ace5551eaa3e55a66a24b5717a72ad3b96a0bf4a77a85ed34a6a155505aa9f853f56a3fd550aa96cd36d2a2095242a66053a4698df502fa7ffd3d16a0114abfa5a6d36729f654b0aa466d3fea99f348aaa762d274a996f4c09a65ad367a94bf4657a50ed36328c7f4c81a61fd2b3a93bd48a3a4c9d2a5696bd4c03a424d241e8e194159a3fb529ba8adb4a17a1b4d2af67d7949dba6d5518c280c74a15a48ad18f29ad346b1a183cfafe8a5745eba3bf5182689674321a243522ca82234717a00ad1e628dab46aea04cd0d5e87ff44609f4dd066e84b74550a090d03328b0b432ba036504c284d7429e9fea4f906911344e69fa7cf4ae7d4b43d3a15c516fa748b40e1a06dcf19e7d973b7d9e7bcf6de67e340a69e03cff227e9b3e7b9e2e4f5be7cad3b719ecfcee0e76ad404b9b7ecccf67a6d3df39ee55030e6e3737559d31cf68a7a3738159d984eece830f3a379c9bcea5e78db39e29cf8cede26c1b3abe9cdacd1d663cf352f98aa4e686768339bf99e0ce8626c3338ad9c074dce66a8f36679aedccb8e77ed34339bfecd67e5ebf36b09b14cda5e633334469a804df8668c936499b6e4cfde62bb312197c1cdf0e674f36829719cc08a674930fb9953cd42e5ca330199935cc6965dcf307995c24c69a640b265998914c05a5f1f2f219908cacce607d3209980ecb0ee62c9324b9764cbf7652532ce496e6cac2664e5335298ffcbe665cc7286d954bca5965b7d32c096ff4b8f6561928e1938ccb2b65ab326779449cadce5b312839921ecb59253d528ed943acc80e5a63232f9355492d64ddf2b169242ca45e55f5279494414a6f6519f29539188ca47655412d5f902fcb5a24f2f24fd930eca00249d3297492e7c9b5e5ef7213d92dbc876640d7277492a648e2a42e721ce9320c961e46a71e2b8f99c8e62505521c78f90c8b864a43209e8f5dc78a24bc91dfb923448c263e2b22229190c7b2a3b731e378e2d48e0245c51b37901fc89ee39271ccf8d2e488663ecf1ec18e13c795633b71fd88cc9c71162d0f1d598d31c74b2351b1f048e1a4628e376519918b9f4708a35bd18678f2e46de637d115f78b5a4750634b31a688c7145c76368713ff8a62c6cae2f07176b8d5bc62e2332912a98a86c35162f9f1b8c8cddc5ffa34431a388c9fc67fe29eb15438bc944aee315f13998990c556e2ddb13bd8be6460ca28c513a58b0b453c22b4f150487a4c4866211b1499896b445062cc917a48a9d440121fc1189a882bc562627b116a086d5c40ce2e310dbd8a0bc42662cff0ea185e74437a1deb14b68729c45d21fbf091f896243ab61ac709b5844ac54ba20610c858692c388e159f10c6859243d561d67100d88a9c1fb613e30de182acc0b5e171f08ef84aac19fe195f08a486f3c2fbe17450a5d85a24156a1136ff7183a5c1da60c4b0dcd8383423ee192f08638507c1a2207ef06df82d6bf20e097b088382e5c13fe0c7701998243c1dce0c710a288336c196e0c2f04678189c12961073027d7eaac0a3e0ad306a381d6406c600c308248440c0b6a02c7061081a3c053dfe53010d835641b82027f03977f40c27f9fddb04108075beffdfe3b00d97f66400c5fc1f02897e183edd5f1fefaaf82863eeddf5d2fbf97f873f3460134fce97d66bf3edfc4efbc37cb5be6e5f732f8497efec01ddefcaf9dd7c5bbe595ec3afa917ba4bfc25fb0af99f80653f471ee56fe317cfabf7a5f546f3057be0be4edf51efb667bb8beb69f2c0fe197eb23d8bdf35cf64d7a3fbe37de93af54b7883bd6bdef76fc337c2ebcb6de796f4eb7955bccfdeb7cf44375efbcb9de00af2277886bc2cde1aef1c779c1bc20df1dcf25178a1bce85e26ef0a176b2bb745ebbeef0978e6bc769e3d6f6fe77b4be551dcc2f20378d4bb51de2eeed8f79983a485dc1af28a79303b60de052f29a7526bb775d1fae8f178d3bbabddd76edbf753bbc051de6ceba37697bd221e048ea4878d1ba16dd7a0f3987604b9bcde3b8eedd7607bb955d632edf97400ba809cd1aea577567b95fdd9e0e97674f6ba1fdcc74e6c974f0b914dd158e36f743cb8d8dd2d8e6b7732c392e9cc50e97f7306b9eb9d4cae94b745db9e1dcab6e43073093a6d1c6bae4297103b7bedc882df6172e9b89b5cac2e45f705eb96e5c7e2df7371bdb8505cd28e2507022b9279c134e9887024386e5c360e4fb716fb78bdc3dee5866f4ab849dbf22df5370513755dc054e68a6ffbb7875bb3adddb6fbcb734dbf3ce0ed700db7389b5c2e13c70353830dbc34e1b46fee37479b982deb76d593717db14ed9796df1b6f99b1ccdb756cdab692db810dac96db2b73f9be1ade3b6e84b7195b3eedd036a0ab566dade2db2f6bf9b4fc9b622dabe6d1435f9db964dcdc6c9c36ca9ad16d92b6ca53644db0b2d6986b41b6015b6c6d7796cd3b64f5af8ed60e6a46b5929aed2d2bf6c843581da0e6d3316a64b5ab1a736d45b6938b5a75a856d547679db57fda77cd6af6950b7c2daf02d1ab6a94b4ab5ada2d3256866b37f59d86d3506851b5289a9a6d5e76931b383da6aad29e668fb56a99f20d36b68f434d3da1d2d0506848b4389a106cb5d6763b2d2d9eb2cf1863f5b3efd9b24ccc965c9b47e59782ceeb66bbb3295985ecd1d6723338599dc8cb3066a4b272d9816cc4166e5b26f19902c92f645ab32fd96ecca5364f9b27b5961ec91b65efb23958a2acad16293b213d8b56c9da672d329119246cb1b63ceb27e190bac329635cb25c992bac8496104b18fd8d5ac2bd639c30ba1943aca5e636bb02cd9066c7ce6398b04dd89c0c48062a8b0d658f6cc3c66131b14918928c4eb626cb13dd8c96c57b60d0b0ee9842ac185603bb06c98052bf9a6145b0b6d7a3ac1d96028b0f6d88a6c2226039308298016c405620a312819512be315fa2b0db183ccc0f85f7eafff57842bdcc5d3eaf9417d2ebc125f36af8e98142be915ebbafe1177c6b8435f9fafebd7e86bca55cfb2ee7576acc1285d68ae7e57760bbda5e00ae2ed7904b96a5c9faed11746ab7415c1eae8457680b70b5cd5ae2bd761cb8a95ebf2e9ed7d10b9c15b31ad67570beb8b659cfad2556342b9315a65ae4b57112b6165cadadd9970feb66f59abad75d6ebeb4655a4cac33d5a5ab69c5b182d41169f0b76b5b6f2efa55f6ab249598dad4356500b3b159fe2be1557c6b0d95849aca3d67d6b4f05b69acac96306af0d5944ad4456146afc257feac7b16122afe95708ac4d55ddeb10b57caacd795c12b32a552dab8195262b39c574aaba61598eb3c95690ab9ad5b14af6e581a2b4d15ec4ace55564ab6515b40acb555afaa9a55892ab6354d22b009564ca745553f29d8d5a98a67356dda93b54fe6a8bf557d2a1e155b0aab754e42a0f1548ca8cb5384aa475548aaa0f534c2a1f94ea2a772540f28a254c6ea6ee549929d495556a739525ea95dd4c2ca8aa5317a936d50b8a6aa5180a93e54542a42d5141aa3d94ac0a1b15213a97c145dea11b53eb2843d3c00a3675392281314b7aa42e52e128f214092a08851efa86954718a02b4fc1a8a554730a3a7503ca708d3cbaa63a4ee3a8575428a9de850d1a90c535529d1f4f412729d392c9f934df9a8c513eee998f4df5273d533729d924c82a7d21374a9a5b4e46274ad40329c324e4326f913dc89d344edb2698538229c2f4df126d9135b295634e9026f312b3e97434e49a5f1d352a9ccb4f7e26811328e96654cf4a69fd32ca93e94bdda5bd5298298754cf3260552e1a97984c03a66c532b495424bf5a63652c8e9cb74b77a4e0d2946985b4b7024fed2ce496e94933a5891267c946e497424d4c000095cc4916a45a925da92cf4b1c255b526ee92f34b3624b1924bc939f48c2a4f4521f6973b47eaa4795205e90f548b2234451fa4904548efa4895248a915548c8a3ffd230c930247f223edd203692cc47f4239351b368f0a457aa26650e8e89c04636a387d1e928db3447aa30fd1c228c0f4733a2fdd11fa89db44f8a331115068cb74553a374916c28906457fa2c89159c890944c9a32d51be087ad4354a2d4113aa829743fda281515548a444349a1ec10e7688e943dca1ac50d9288854394a20d50a8286d2456a217ad0d0e884343d4229750afe8516422ca1e0d0e1c82b542fd21b95034e876e4187a10e505a0829e4313a0ff50d2287383fbca119906ae811143991ff4d01aa85ca419820f31014a80fc40e8a1264fdea8193410e1fee101fe83d23f3ea08f500e07edb407b200f107147fe340259f575040882b93fa79fb3102127fc73e941f784fd6c7f493fa51fc10fa427d973e3f9f998fe267eb740c81f448fc967c053cf01f68d002a796d3f2520144fa067a763c839e20cf7ea7e1b3ec39e608f2fe789e3d811e71cf8f87b6e3b141f274f2807a153d999e1b0f2927a423dba9ea14f5207b4b3b399ea68f3d07a543c2e9da6cef267a3f3c889df3ced3c77b83dfc1e05cecac79773b9c9d99ceac477d93b651e894e94a74753ad81db74e68c75563ab29e0d4ebb0766b3b309cca4e18872d13ae71d124eb3e737738f81c5a4e47074a83b821c13ce6b673b539a51c7fce422721d379d9d148e68070133a1e1cc28eec86d1f39bc9aeace7c47257376a9bb9cde0a70da374e1ca88dfc26ef334b89b938e5746c7d380d1c9d0da506e2835129b4e0dfc66c1136131bbf4de826dc238009a42cd7b06cb935ab9b770d73e6e1c36359a72cd9a86cbc36041a180d8ac6d74355d9a760d8246bed35de9a864cce46b42343f9a384cf5e695933df1ab8cceec6908350399fa0d09e674735591a808cf0a675333a49a6a8d45e673d33db1a280cc4264c7321599c8ccb9e64df342119b80d012676b31d999784c89264503276199a0cac86081313499070c3a6628d328d98404c6b2611f32009860cbf92605930f2984b8c20461f4304d9808cbe7e600c2f3f9868cc29263bf305e97e64c3105c15303598ff0c654617f2f5818254be06603e2f96978b8b8125b372e3d988c0b6325e192f3c97a2cb9025bf72e589658cbbce5add2eb297b38b6da5df62d9596c8cbc985c9d2e2f170ccaf4259692e319736cbabe5c0c2ed816d0cbb0858df2c0696424b3105ab32d1d96b44b9885ccc2c3395f44b7f458832d2716d60b5ae57c52dac96ddcb2a8595e2b9a95f74b28a569f2b9395d1ca72856572be6163e0a70e567c2b7d1586cab0a57532b24953bcabfa541d2bb915d38a5e2549b2b3a95cb0aa5c53b22a6895314a7fa56042a95944d4ade657ba2aeb94deca11a55b929b795618a7924fa928b593f1ca8e4522b292b1484c9f764fd928a093cdca4f2511128709445ca468506d27cb94c78a03e4f13285d146f4a2464fef29f213bd49ebe4e5f2765941e49f224d272890946109d9e4ddb270b945a09b944f29271313c2c977e4d3f26b39417896ca4d2a251b13398999a4c6e25a993394944e4c7a267c12c5c959e4ca925c9140f093424b54257e12edc96fa497925669282492aa4a7324599224c91f2492b256f1267495164965229793010975c47a524b09272c8e1e48182426914448dca4791223491b888e62481b225891a148e004493232390cc48e6844ff21f291f3c8a0a438b221091874883640a922bd10f1c891042a721ea114b485ea43b52207800008d22436120ff9084488ea418d218f914ec804a4103200f8fd4c835646c2211191328850c40cd20cf9001c848241d822008f6bc8260408e2057903107db63dcd1d9c9033880bc3eba1ea78fa987b703d2c1fcf0fce47aa03e841f198f63081ae3f381f120f3ec7c363c121f980eff0796639bf1fcc0f8d079fe3a0d1d4e9001478823c3c1e148eabc77f23c1a1cb88e384723a3a5b1d7e8f0ec72ca3b6d1dd70e7bc6ff03b311d2a8def0701e38611d6e0e3b4739239c61c9d8efa870c638c31bbc8f34474dc373d1b7d8e4486f84380c1b1d8d9946c5837b01ac38d0b86a7437191bd48da9c6cb237fb1b3d0ddf46b2637dd1b0a0d5806d60342b1ae78d3c4698835ed1a818d21467e4342c1a518cc8c6640337a19e00d004671e3251195c0c5fc6948345819530d17863703260198e8c62c64c834e919528c884644e310e18a78c9ec61c632d019558bc24602e2f42171b8c3145f622e4317758c1bc60f430c3182f8bd1460222edc180d8bf9c582a2f1517ae8c1585d0a2efe170c8b1445d3c2eaa17650b7445dc02bf716fc0b2045c0a2dd8162a8b33c5f5c2d3b15ea0a7fc58f02aad15bc8ac64597a2a3516098aeec52422b2615148afc859162a1a14d28a68052142b2515238ab50536228a315178a7e44ecc287614bf8a0a45218276b14910a43c500228dc143e89f5c507027bd139789c9c4d1a288813608a32c4c0627b3137589b0049d225e5125c897bc4bf62625133809a644cf2270c1163898004ada25b6123b898cc480a240912e1091ec4b582394117b89588468a22bb120608e08467e24861190890d445f622a911d3084a445a2225e108b885b8445222be118988dc841aa206f105e886ac3f3a211410798890442ca1f190fbf881d441f220100fa18827c40da1f7310da080cc3aea22110f2f87b5c3f8a1e210fb207a843cde1e7b0f4c873343d181f3b0e7e878b43b441c190eaa0743c39be1c5b0ee787670377e1b830e60870ac3a4a1c250e5e0719038fe1b1d0da3870dc36e21ca00d2b86f50366c1ba20dd386adc336a1af30df5069a436221a1b0d5e85f84335e1aa80c7186938335a1a090c8586740315c18b30c9a85edc2e1e194c0ba8860f82faa174b0bb485eac300c162b0b9e059b42b6e163b0c0e862842dc4172b0b6c85c6c2c9e15890b2185c0c2e1817750afa85d382806156e0ab3058d028ba16650aa2855042a5e153509e68564c28f613b509c5853ac27ee140d0a1684eec263a13a60a0804e6c25721302098984b9823f21361091a84b2c24c4125008e504bb0249a11d808a1044e42302121e090a047582334119308bb043ac214011ac087d0429c219410310807042bc1fd20f1707e583f301fe00fc807d403d801c720f44076d83a101e4c0f0307b1036441c2a0eeb06b3835541d1a0e2206fb838241c4e0e2a06f5835241c260d5c060e8350c1a7a0d1f063582f3c177a0de8061d82f7c1afa0c4705b48342018420c4d05cc82e4c19920b5705c382bec16c20a0d05848296c164e0a6a057582c281516095904978286414e609d705a4827d41336094704f7823cc13d4091104da0235413ec085d0491826f41272086404078243c1126091804d5822080f1607b503bb81eb40d8a08e8046801d0c100e075c039c01a9c0d1e06e3037301aa80d120617036a819c40bce065c034f818800d0e063902de816ac0c76051e02c6814cc0c1005fa02b60160409ee060302668143c08c2050902328138c08e0044d021a0113c080e041f01e780f9c0736037b01c980fc0074a02e701c780b5405fa031701c480ca406cc02f3018880ab8055002ab016c80b1c0502025e00f5808fc048001d90124808100000022200ce806a8035e01dc00cf006b002e6015900b580464025601050094004ec022200ef007c802b4017e00d1004d801c40190007d0037801e000a60080002d0012c0094003f001480078003a0015000780024000c0000
private def candidate (n : ℕ) := (witnesses >>> (17*n)) % 131072
private def skip (n : ℕ) : Bool := n == 0 || n == 41 || n == 666 || n == 1277 || n == 2701

private theorem prime_bits : A347259Sieve.calcPrime 17 = pr := by decide
private theorem semi_bits : A347259Sieve.calcSemi 17 = rev := by decide

private def validRaw (wp wr pp n : ℕ) : Bool :=
  let h := candidate n
  skip n || (decide (h ≤ 131071) && pp.testBit (2*h+1) && ((wp &&& (wr >>> (18*(131071-h)))) % 262143 == n))


private def forceNat (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y+1 => f (y+1)

private theorem forceNat_eq (x : ℕ) (f : ℕ → Bool) : forceNat x f = f x := by
  cases x <;> rfl

private def valid (n : ℕ) := validRaw (A347259Wide.widen 17 pr) (A347259Wide.widen 17 rev) (A347259Sieve.calcPrime 18) n

private theorem allChecked : forceNat (A347259Wide.widen 17 pr) (fun wp =>
    forceNat (A347259Wide.widen 17 rev) (fun wr =>
    forceNat (A347259Sieve.calcPrime 18) (fun pp => Nat.allLTTR 2702 (fun n _ => validRaw wp wr pp n)))) = true := by decide

private theorem valid_all : ∀ n : Fin 2702, valid n = true := by
  intro n
  exact (Nat.allLTTR_eq_true.mp (by simpa only [forceNat_eq] using allChecked) n.val n.isLt : valid n.val = true)

theorem positive_interval (n : ℕ) (hn : n ≤ 2701)
    (h41 : n ≠ 41) (h666 : n ≠ 666) (h1277 : n ≠ 1277) (h2701 : n ≠ 2701) : a n ≠ 0 := by
  by_cases h0 : n = 0
  · subst n
    apply exists_ways_nonzero Nat.prime_two
    simp [ways]
    intro x hx px
    have := px.two_le
    omega
  have check := valid_all ⟨n,by omega⟩
  change valid n = true at check
  simp [valid,validRaw,skip,h0,h41,h666,h1277,h2701] at check
  obtain ⟨⟨hle,hprime⟩,hcount⟩ := check
  apply exists_ways_nonzero ((A347259Sieve.calcPrime_bits (d := 18) (i := 2*candidate n+1) (by omega) (by decide)).mp hprime)
  rw [A347259Wide.wide_ways (d := 17) (pr := pr) (rev := rev) (by decide) (by omega)]
  · exact hcount
  · intro i hi
    rw [← prime_bits]; exact A347259Sieve.calcPrime_bits (by omega) (by decide)
  · intro k hk
    rw [← semi_bits]; exact A347259Sieve.calcSemi_bits (d := 17) hk (by decide)

end A347259Cert.DirectInterval2701

#print axioms A347259Cert.DirectInterval2701.positive_interval
