import OMAStatements.S_oeis_a347259
import Mathlib

/-! Kernel proof of finite H2 and a uniform lower bound on the odd tail. -/

/- Source module LargeDivisor. -/
section

namespace A347259.FullSieve

open ArithmeticFunction

/-- A composite below `(L+1)^2` has a proper prime divisor at most `L`. -/
theorem prime_screen {n L : ℕ} (bound : n < (L+1)^2) :
    n.Prime ↔ 2 ≤ n ∧ ¬∃ d, d.Prime ∧ d ≤ L ∧ d < n ∧ d ∣ n := by
  constructor
  · intro p
    refine ⟨p.two_le, ?_⟩
    rintro ⟨d, hd, _, hlt, hdiv⟩
    rcases (Nat.dvd_prime p).mp hdiv with he | he
    · exact hd.ne_one he
    · omega
  · rintro ⟨hn, hex⟩
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    have hle : n.minFac ≤ L := by
      by_contra! h
      have := Nat.pow_le_pow_left (show L+1 ≤ n.minFac by omega) 2
      omega
    exact hex ⟨n.minFac, Nat.minFac_prime (by omega),hle,
      (Nat.not_prime_iff_minFac_lt hn).mp hc,Nat.minFac_dvd n⟩

private theorem two_le_factors {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) : 2 ≤ cardFactors n := by
  have := cardFactors_pos_iff_one_lt.mpr (show 1 < n by omega)
  have ne : cardFactors n ≠ 1 := fun h => hc (cardFactors_eq_one_iff_prime.mp h)
  omega

private theorem split_min {n : ℕ} (h : 2 ≤ n) :
    ∃ p m : ℕ, p.Prime ∧ n = p*m ∧ (∀ d : ℕ, 2 ≤ d → d ∣ n → p ≤ d) := by
  obtain ⟨m,hm⟩ := Nat.minFac_dvd n
  exact ⟨n.minFac,m,Nat.minFac_prime (by omega),hm,fun _ => Nat.minFac_le_of_dvd⟩

/-- If Ω(n)≥3, the product of the two least prime factors with multiplicity
is a proper semiprime divisor with cube at most `n^2`. -/
theorem semiprime_screen {n L : ℕ} (bound : n^2 < (L+1)^3) :
    cardFactors n = 2 ↔ (2 ≤ n ∧ ¬n.Prime) ∧
      ¬∃ d, cardFactors d = 2 ∧ d ≤ L ∧ d < n ∧ d ∣ n := by
  constructor
  · intro c
    have hn := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors n by omega)
    refine ⟨⟨hn,fun p => by have := cardFactors_eq_one_iff_prime.mpr p; omega⟩,?_⟩
    rintro ⟨d,dc,_,hlt,k,hk⟩
    have dpos := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors d by omega)
    have hk2 : 2 ≤ k := by by_contra! hle; interval_cases k <;> simp_all
    have := cardFactors_pos_iff_one_lt.mpr (show 1 < k by omega)
    rw [hk,cardFactors_mul (by omega) (by omega)] at c
    omega
  · rintro ⟨⟨hn,hnc⟩,hex⟩
    by_contra h
    have hn3 : 3 ≤ cardFactors n := by have := two_le_factors hn hnc; omega
    obtain ⟨p,m,hp,hnm,hminp⟩ := split_min hn
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    have hpm := cardFactors_mul hp.ne_zero hm0
    have hp1 := cardFactors_eq_one_iff_prime.mpr hp
    rw [←hnm] at hpm
    have hm2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors m by omega)
    obtain ⟨q,k,hq,hmk,hminq⟩ := split_min hm2
    have hk0 : k ≠ 0 := by rintro rfl; simp_all
    have hqk := cardFactors_mul hq.ne_zero hk0
    have hq1 := cardFactors_eq_one_iff_prime.mpr hq
    rw [←hmk] at hqk
    have hk2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors k by omega)
    have hprod : n = p*q*k := by rw [hnm,hmk,Nat.mul_assoc]
    have hqle : q ≤ k := hminq k hk2 ⟨q, by rw [hmk,Nat.mul_comm q k]⟩
    have hple : p ≤ k := hminp k hk2 ⟨p*q, by rw [hprod,Nat.mul_comm (p*q) k]⟩
    have hcube : (p*q)^3 ≤ n^2 := calc
      (p*q)^3 = (p*q)^2*(p*q) := by ring
      _ ≤ (p*q)^2*(k*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hple hqle)
      _ = n^2 := by rw [hprod]; ring
    have hsmall : p*q ≤ L := by
      by_contra! hl
      have := Nat.pow_le_pow_left (show L+1 ≤ p*q by omega) 3
      omega
    have hdc : cardFactors (p*q) = 2 := by rw [cardFactors_mul hp.ne_zero hq.ne_zero,hp1,hq1]
    have hlt : p*q < n := calc
      p*q = p*q*1 := by simp
      _ < p*q*k := Nat.mul_lt_mul_of_pos_left hk2 (Nat.mul_pos hp.pos hq.pos)
      _ = n := hprod.symm
    exact hex ⟨p*q,hdc,hsmall,hlt,k,hprod⟩

theorem prime_iff_no_small_prime {n : ℕ} (hn : n < 8388608) :
    n.Prime ↔ 2 ≤ n ∧ ¬∃ d, d.Prime ∧ d ≤ 4096 ∧ d < n ∧ d ∣ n :=
  prime_screen (hn.trans_le (by decide))

theorem semiprime_iff_no_small_semiprime {n : ℕ} (hn : n < 8388608) :
    cardFactors n = 2 ↔ (2 ≤ n ∧ ¬n.Prime) ∧
      ¬∃ d, cardFactors d = 2 ∧ d ≤ 65536 ∧ d < n ∧ d ∣ n := by
  have sq := Nat.pow_le_pow_left (show n ≤ 8388607 by omega) 2
  exact semiprime_screen (sq.trans_lt (by decide))

end A347259.FullSieve

end

/- Source module PeriodicMasks. -/
section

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

end

/- Source module ReverseOdd. -/
section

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

end

/- Source module TrialMasks. -/
section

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

end

/- Source module SieveData. -/
section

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

end

/- Source module SmallDivisor. -/
section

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


end

/- Source module SieveBridge. -/
section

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


end

/- Source module ForwardSemi. -/
section

namespace A347259Sieve

/-- Reverse a word formed from the low `2^d` bits of `x`. -/
def reverseLow : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | d+1, x =>
    let w := 2^d
    (reverseLow d (x >>> w) % 2^w) ||| (reverseLow d (x % 2^w) <<< w)

theorem reverseLow_bit (d x i : ℕ) (hi : i < 2^d) :
    (reverseLow d x).testBit i = x.testBit (2^d-1-i) := by
  induction d generalizing x i with
  | zero =>
    have e : i=0 := by simpa using hi
    subst i
    change (x % 2^1).testBit 0 = x.testBit 0
    rw [Nat.testBit_mod_two_pow]
    rfl
  | succ d ih =>
    rw [reverseLow, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, pow_succ]
    rw [pow_succ] at hi
    have pos : 0 < (2:ℕ)^d := by positivity
    by_cases small : i < 2^d
    · simp only [small,Nat.not_le_of_gt small,decide_true,decide_false,Bool.true_and,
        Bool.false_and,Bool.or_false]
      rw [ih _ _ small, Nat.testBit_shiftRight]
      congr 1; omega
    · have le := Nat.le_of_not_gt small
      simp only [small,le,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or]
      rw [ih _ _ (by omega),Nat.testBit_mod_two_pow]
      rw [decide_eq_true (show 2^d-1-(i-2^d) < 2^d by omega),Bool.true_and]
      congr 1; omega

theorem forward_from_calcSemi {d j : ℕ} (hj : j<2^d) (hw : 2*2^d≤262144) :
    (reverseLow d (calcSemi d)).testBit j=true ↔ ArithmeticFunction.cardFactors (2*j+1)=2 := by
  rw [reverseLow_bit _ _ _ hj]
  exact calcSemi_bits (by omega) hw

/-- Extract odd indices in increasing order in one pass over the sieve word. -/
def oddPositions : ℕ → ℕ → ℕ
  | 0,x => if x.testBit 1 then 1 else 0
  | d+1,x =>
    let w := 2^d
    (oddPositions d (x % 2^(2*w)) % 2^w) ||| (oddPositions d (x >>> (2*w)) <<< w)

theorem oddPositions_bit (d x j : ℕ) (hj : j<2^d) :
    (oddPositions d x).testBit j = x.testBit (2*j+1) := by
  induction d generalizing x j with
  | zero =>
    have e : j=0 := by simpa using hj
    subst j
    cases h : x.testBit 1 <;> simp [oddPositions,h]
  | succ d ih =>
    rw [oddPositions, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    rw [pow_succ] at hj
    by_cases small : j < 2^d
    · simp only [small,Nat.not_le_of_gt small,decide_true,decide_false,Bool.true_and,
        Bool.false_and,Bool.or_false]
      rw [ih _ _ small,Nat.testBit_mod_two_pow,decide_eq_true (show 2*j+1 < 2*2^d by omega),Bool.true_and]
    · have le := Nat.le_of_not_gt small
      simp only [small,le,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or]
      rw [ih _ _ (by omega),Nat.testBit_shiftRight]
      congr 1; omega

def calcForwardSemi (d : ℕ) : ℕ :=
  let w := 2*2^d
  oddPositions d (compositeMask w &&& ((2^w-1) ^^^ heavyMask w))

theorem calcForwardSemi_bits {d j : ℕ} (hj : j<2^d) (hw : 2*2^d≤262144) :
    (calcForwardSemi d).testBit j=true ↔ ArithmeticFunction.cardFactors (2*j+1)=2 := by
  rw [← forward_from_calcSemi hj hw, reverseLow_bit _ _ _ hj, calcSemi,
    reverseOdds_bit _ _ _ (by omega), show 2^d-1-(2^d-1-j)=j by omega,
    calcForwardSemi, oddPositions_bit _ _ _ hj]

end A347259Sieve

end

/- Source module FullMasks. -/
section

namespace A347259.FullSieve

open A347259Sieve A347259Cert ArithmeticFunction

/-- All proper multiples of prime divisors at most 4096. -/
def composites (width : ℕ) : ℕ := collect width primeFlag 12 1

/-- All proper multiples of semiprime divisors at most 65536. -/
def threeOrMore (width : ℕ) : ℕ := collect width semiprimeFlag 16 1

theorem composite_bit {n width : ℕ} (hn : n < width) (hw : width ≤ 8388608) :
    (composites width).testBit n = true ↔ 2 ≤ n ∧ ¬n.Prime := by
  rw [composites,collect_bits hn _ _ _ (by decide)]
  have p := prime_iff_no_small_prime (hn.trans_le hw)
  constructor
  · rintro ⟨t,_,hb,flag,lt,dv⟩
    have prime := (primeFlag_iff t).mp flag
    have := prime.two_le
    exact ⟨by omega, fun np => (p.mp np).2 ⟨t,prime,by omega,lt,dv⟩⟩
  · rintro ⟨two,np⟩
    by_contra! h
    apply np (p.mpr ⟨two,?_⟩)
    rintro ⟨t,prime,hb,lt,dv⟩
    have := prime.two_le
    exact (h t (by omega) (by omega) ((primeFlag_iff t).mpr prime) lt) dv

theorem threeOrMore_bit {n width : ℕ} (hn : n < width) :
    (threeOrMore width).testBit n = true ↔
      ∃ d, cardFactors d = 2 ∧ d ≤ 65536 ∧ d < n ∧ d ∣ n := by
  rw [threeOrMore,collect_bits hn _ _ _ (by decide)]
  constructor
  · rintro ⟨t,_,hb,flag,lt,dv⟩
    exact ⟨t,(semiprimeFlag_iff t).mp flag,by omega,lt,dv⟩
  · rintro ⟨t,c,hb,lt,dv⟩
    have pos := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors t by omega)
    exact ⟨t,by omega,by omega,(semiprimeFlag_iff t).mpr c,lt,dv⟩

def calcPrimeBits (width : ℕ) : ℕ := (((2^width-1) ^^^ composites width) >>> 2) <<< 2

/-- At bit j, classify the odd integer 2j+1. -/
def calcForwardSemi (d : ℕ) : ℕ :=
  let width := 2*2^d
  oddPositions d (composites width &&& ((2^width-1) ^^^ threeOrMore width))

/-- The high-lane selection input for prime targets P=2j+1. -/
def calcOddPrimeBits (d : ℕ) : ℕ := oddPositions d (calcPrimeBits (2*2^d))

theorem calcPrimeBits_correct {n width : ℕ} (hn : n < width) (hw : width ≤ 8388608) :
    (calcPrimeBits width).testBit n = true ↔ n.Prime := by
  rw [calcPrimeBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  by_cases two : 2≤n
  · rw [show 2+(n-2)=n by omega,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    have hc := composite_bit hn hw
    cases h : (composites width).testBit n <;> simp_all
  · simp only [two,false_and,false_iff]
    exact fun p => two p.two_le

theorem calcForwardSemi_correct {d j : ℕ} (hj : j < 2^d) (hw : 2*2^d ≤ 8388608) :
    (calcForwardSemi d).testBit j = true ↔ cardFactors (2*j+1) = 2 := by
  have hn : 2*j+1 < 2*2^d := by omega
  rw [calcForwardSemi,oddPositions_bit _ _ _ hj,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,composite_bit hn hw,
    semiprime_iff_no_small_semiprime (hn.trans_le hw)]
  have hc := threeOrMore_bit hn
  cases h : (threeOrMore (2*2^d)).testBit (2*j+1) <;> simp_all

theorem calcOddPrimeBits_correct {d j : ℕ} (hj : j < 2^d) (hw : 2*2^d ≤ 8388608) :
    (calcOddPrimeBits d).testBit j = true ↔ (2*j+1).Prime := by
  rw [calcOddPrimeBits,oddPositions_bit _ _ _ hj,calcPrimeBits_correct (by omega) hw]

theorem full_input_masks (j : ℕ) (hj : j < 4194304) :
    ((calcPrimeBits 4194304).testBit j = true ↔ j.Prime) ∧
    ((calcForwardSemi 22).testBit j = true ↔ cardFactors (2*j+1) = 2) ∧
    ((calcOddPrimeBits 22).testBit j = true ↔ (2*j+1).Prime) := by
  exact ⟨calcPrimeBits_correct hj (by decide),calcForwardSemi_correct (d:=22) hj (by decide),
    calcOddPrimeBits_correct (d:=22) hj (by decide)⟩

end A347259.FullSieve

end

/- Source module StrideMask. -/
section

namespace A347259.FullSieve

open A347259Sieve A347259Cert

private theorem geometric_add (d a b : ℕ) (hd : 0 < d) :
    geometric d (a+b) = geometric d a + (geometric d b <<< (d*a)) := by
  induction b with
  | zero => simp [geometric]
  | succ b ih =>
    rw [← Nat.add_assoc, geometric_succ hd, ih, geometric_succ hd, Nat.mul_add, pow_add]
    simp only [Nat.shiftLeft_eq]
    ring

/-- Construct a stride pattern by doubling the prefix once per binary digit of the count. -/
def strideRounds (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1,c =>
    let half := c/2
    let g := strideRounds d f half
    let both := g + (g <<< (d*half))
    if c%2 = 0 then both else both + (1 <<< (d*(half+half)))

private theorem strideRounds_eq (d f c : ℕ) (hd : 0<d) (hc : c<2^f) :
    strideRounds d f c = geometric d c := by
  induction f generalizing c with
  | zero =>
    have : c=0 := by simpa using hc
    simp [this,strideRounds,geometric]
  | succ f ih =>
    rw [pow_succ] at hc
    simp only [strideRounds, ih (c/2) (by omega), ← geometric_add _ _ _ hd]
    split_ifs with he
    · congr 1; omega
    · have e : c=c/2+c/2+1 := by omega
      conv_rhs => rw [e,geometric_succ hd]
      simp [Nat.shiftLeft_eq,Nat.add_comm]

def fastGeometric (d count : ℕ) : ℕ := strideRounds d (count.log2+1) count

theorem fastGeometric_eq {d : ℕ} (hd : 0<d) (c : ℕ) :
    fastGeometric d c = geometric d c := by
  apply strideRounds_eq _ _ _ hd
  by_cases h : c=0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

def fastProperMask (width d : ℕ) : ℕ :=
  (fastGeometric d (width/d+1) <<< (2*d)) &&& (2^width-1)

theorem fastProperMask_eq (width d : ℕ) (hd : 0<d) :
    fastProperMask width d = properMask width d := by
  rw [fastProperMask, fastGeometric_eq hd, Nat.and_two_pow_sub_one_eq_mod,properMask]

/-- Balanced union of an arbitrary family of words over a dyadic divisor interval. -/
def maskUnion (leaf : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,s => leaf s
  | k+1,s => maskUnion leaf k s ||| maskUnion leaf k (s+2^k)

theorem maskUnion_bit (leaf : ℕ → ℕ) (k s j : ℕ) :
    (maskUnion leaf k s).testBit j = true ↔ ∃ d, s≤d ∧ d<s+2^k ∧ (leaf d).testBit j=true := by
  induction k generalizing s with
  | zero =>
    simp only [maskUnion,pow_zero]
    constructor
    · intro h; exact ⟨s,by omega,by omega,h⟩
    · rintro ⟨d,h1,h2,hit⟩
      have e : s=d := by omega
      simpa [e] using hit
  | succ k ih =>
    rw [maskUnion,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨d,hs,hd,hj⟩ | ⟨d,hs,hd,hj⟩) <;> exact ⟨d,by omega,by omega,hj⟩
    · rintro ⟨d,hs,hd,hj⟩
      by_cases h : d<s+2^k
      · exact Or.inl ⟨d,hs,h,hj⟩
      · exact Or.inr ⟨d,by omega,by omega,hj⟩

def fastCollect (width : ℕ) (includeD : ℕ → Bool) : ℕ → ℕ → ℕ :=
  maskUnion (fun d => if includeD d then fastProperMask width d else 0)

theorem fastCollect_eq (width : ℕ) (f : ℕ → Bool) (k s : ℕ) (hs : 0<s) :
    fastCollect width f k s = collect width f k s := by
  induction k generalizing s with
  | zero => simp [fastCollect,maskUnion,collect,fastProperMask_eq width s hs]
  | succ k ih =>
    change fastCollect width f k s ||| fastCollect width f k (s+2^k) = _
    rw [ih s hs,ih _ (Nat.add_pos_left hs _),collect]

/-- Direct odd-index sieve. For odd divisor d the proper odd multiples begin at 3d. -/
def oddProperMask (width d : ℕ) : ℕ :=
  let start := d+d/2
  if width ≤ start then 0 else
    fastGeometric d ((width-1-start)/d+1) <<< start

theorem oddProperMask_bit (width d j : ℕ) (hd : d%2=1) (hj : j<width) :
    (oddProperMask width d).testBit j = true ↔ d<2*j+1 ∧ d∣2*j+1 := by
  have dp : 0<d := by omega
  have de : 2*(d/2)+1=d := by omega
  have rev (lt : d<2*j+1) (dv : d∣2*j+1) :
      ∃ t, j=d+d/2+d*t := by
    obtain ⟨k,hk⟩ := dv
    have big : 2≤k := by
      by_contra! h
      interval_cases k <;> simp_all
    have ko : k%2=1 := by
      by_contra! h
      have ke : 2∣k := Nat.dvd_of_mod_eq_zero (by omega)
      have e : 2∣2*j+1 := hk ▸ dvd_mul_of_dvd_right ke _
      omega
    let t := (k-3)/2
    have e : k=2*t+3 := by dsimp [t]; omega
    rw [e] at hk
    exact ⟨t,by nlinarith only [de,hk]⟩
  unfold oddProperMask
  dsimp only
  split_ifs with no
  · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨lt,dv⟩
    obtain ⟨t,he⟩ := rev lt dv
    omega
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      fastGeometric_eq dp,geometric_bits dp]
    constructor
    · rintro ⟨start,t,_,he⟩
      have jrep : j=d+d/2+d*t := by omega
      exact ⟨by omega,⟨2*t+3,by nlinarith only [de,jrep]⟩⟩
    · rintro ⟨lt,dv⟩
      obtain ⟨t,he⟩ := rev lt dv
      have tsmall : t≤(width-1-(d+d/2))/d :=
        (Nat.le_div_iff_mul_le dp).mpr (by rw [Nat.mul_comm t]; omega)
      exact ⟨by omega,t,by omega,by omega⟩

def fastOddComposites (width : ℕ) : ℕ :=
  maskUnion (fun d => if d%2=1 ∧ primeFlag d = true then oddProperMask width d else 0) 12 1

theorem fastOddComposites_bit {j width : ℕ} (hj : j < width) (hw : 2*width ≤ 8388608) :
    (fastOddComposites width).testBit j = true ↔ 2 ≤ 2*j+1 ∧ ¬(2*j+1).Prime := by
  let n := 2*j+1
  have hb : n < 8388608 := by dsimp [n]; omega
  have sem := prime_iff_no_small_prime hb
  rw [fastOddComposites,maskUnion_bit]
  change _ ↔ 2 ≤ n ∧ ¬n.Prime
  constructor
  · rintro ⟨d,_,upper,hit⟩
    split_ifs at hit with cond
    · have p := (primeFlag_iff _).mp cond.2
      obtain ⟨lt,dv⟩ := (oddProperMask_bit _ _ _ cond.1 hj).mp hit
      have dge := p.two_le
      exact ⟨by dsimp [n]; omega,fun h => (sem.mp h).2 ⟨d,p,by omega,lt,dv⟩⟩
    · simp at hit
  · rintro ⟨nge,ncomp⟩
    have ex : ∃ d, d.Prime ∧ d ≤ 4096 ∧ d < n ∧ d ∣ n := by
      by_contra t
      exact ncomp (sem.mpr ⟨nge,t⟩)
    obtain ⟨d,prime,upper,lt,dv⟩ := ex
    have dge := prime.two_le
    have odd : d%2=1 := by
      rcases prime.eq_two_or_odd with rfl | done
      · dsimp [n] at dv; omega
      · exact done
    refine ⟨d,by omega,by omega,?_⟩
    rw [if_pos ⟨odd,(primeFlag_iff _).mpr prime⟩,oddProperMask_bit _ _ _ odd hj]
    exact ⟨lt,dv⟩

end A347259.FullSieve

end

/- Source module CubeCriterion. -/
section

namespace A347259.FullSieve

open ArithmeticFunction

/-- A number with at least three prime factors has a prime factor of size
at most its cube root whose complementary factor is composite. -/
theorem cube_prime_screen {n L : ℕ} (hn : n < (L+1)^3) :
    3 ≤ cardFactors n ↔ ∃ p q : ℕ, p.Prime ∧ p ≤ L ∧ n = p*q ∧ 2 ≤ q ∧ ¬q.Prime := by
  constructor
  · intro h
    have hn2 := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors n by omega)
    obtain ⟨q, eq⟩ := Nat.minFac_dvd n
    have hp := Nat.minFac_prime (n := n) (by omega)
    have qpos : q ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at eq; omega
    have hadd := cardFactors_mul hp.ne_zero qpos
    rw [←eq,cardFactors_apply_prime hp] at hadd
    have hcard : 2 ≤ cardFactors q := by omega
    have hq := cardFactors_pos_iff_one_lt.mp (show 0 < cardFactors q by omega)
    have comp : ¬q.Prime := fun x => by have := cardFactors_apply_prime x; omega
    have dq : q ∣ n := ⟨n.minFac, by simpa [Nat.mul_comm] using eq⟩
    have ple : n.minFac ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd q).trans dq)
    have square : n.minFac^2 ≤ q :=
      (Nat.pow_le_pow_left ple 2).trans (Nat.minFac_sq_le_self (by omega) comp)
    have cube : n.minFac^3 ≤ n := calc
      n.minFac^3 = n.minFac * n.minFac^2 := by ring
      _ ≤ n.minFac*q := Nat.mul_le_mul_left _ square
      _ = n := eq.symm
    have small : n.minFac ≤ L := by
      by_contra! hlarge
      have := Nat.pow_le_pow_left (show L+1 ≤ n.minFac by omega) 3
      omega
    exact ⟨n.minFac,q,hp,small,eq,hq,comp⟩
  · rintro ⟨p,q,hp,_,rfl,hq,comp⟩
    have hpq := cardFactors_pos_iff_one_lt.mpr (show 1 < q by omega)
    have n1 : cardFactors q ≠ 1 := fun hc => comp (cardFactors_eq_one_iff_prime.mp hc)
    have hcard : 2 ≤ cardFactors q := by omega
    have add := cardFactors_mul hp.ne_zero (show q≠0 by omega)
    rw [cardFactors_apply_prime hp] at add
    omega

theorem three_iff_small_prime_times_composite {n : ℕ} (hn : n < 8388608) :
    3 ≤ cardFactors n ↔ ∃ p q : ℕ, p.Prime ∧ p ≤ 256 ∧ n = p*q ∧ 2 ≤ q ∧ ¬q.Prime :=
  cube_prime_screen (hn.trans_le (by decide))

theorem three_iff_prime_le_203_times_composite {n : ℕ} (hn : n < 8388608) :
    3 ≤ cardFactors n ↔ ∃ p q : ℕ, p.Prime ∧ p ≤ 203 ∧ n = p*q ∧ 2 ≤ q ∧ ¬q.Prime :=
  cube_prime_screen (hn.trans_le (by decide))

/-- In the compressed mask, an odd quotient at bit `i` contributes at
bit `p*i+p/2`, with no term for the even prime. -/
theorem odd_three_iff_dilated_composite {j : ℕ} (hj : 2*j+1 < 8388608) :
    3 ≤ cardFactors (2*j+1) ↔
      ∃ p i : ℕ, p.Prime ∧ p ≤ 203 ∧ p%2=1 ∧ j=p*i+p/2 ∧ 2 ≤ 2*i+1 ∧ ¬(2*i+1).Prime := by
  rw [three_iff_prime_le_203_times_composite hj]
  constructor
  · rintro ⟨p,q,hp,hle,eq,hq,comp⟩
    have leading : (2*j+1)%2 = 1 := by omega
    rw [eq,Nat.mul_mod] at leading
    have oddp : p%2 = 1 := by
      by_contra! ne
      have ze : p%2 = 0 := by omega
      simp [ze] at leading
    have oddq : q%2 = 1 := by
      by_contra! ne
      have ze : q%2 = 0 := by omega
      simp [ze] at leading
    have split : q = 2*(q/2)+1 := by omega
    have idx : 2*j+1 = 2*(p*(q/2)) + p := calc
      2*j+1 = p*(2*(q/2)+1) := eq.trans (congrArg (p * ·) split)
      _ = _ := by ring
    exact ⟨p,q/2,hp,hle,oddp,by omega,split ▸ hq,split ▸ comp⟩
  · rintro ⟨p,i,hp,hle,oddp,rfl,hi,comp⟩
    refine ⟨p,2*i+1,hp,hle,?_,hi,comp⟩
    calc
      2*(p*i+p/2)+1 = 2*(p*i)+p := by omega
      _ = p*(2*i+1) := by ring

end A347259.FullSieve

end

/- Source module Stages. -/
section

namespace A347259.Stretch

/-- A register whose first `c` blocks of stride `b` hold respectively `h`
consecutive input bits, with all unused bits zero. -/
def Represents (c b h z x : ℕ) : Prop := ∀ i j, j < b →
  z.testBit (b*i+j) = (decide (i<c ∧ j<h) && x.testBit (h*i+j))

abbrev Masks := ℕ → ℕ → ℕ → ℕ

def Fits (mask : Masks) : Prop := ∀ p l n i j, 0 < p → l ≤ p → j < p →
  (mask p l n).testBit (p*i+j) = decide (i<n ∧ j<l)

/-- Split all `2h`-bit blocks at the same time. The low bits stay at their
positions, and the high half of each block moves into a new `b`-bit lane. -/
def splitBlocks (mask : Masks) (b h c z : ℕ) : ℕ :=
  let m := mask (2*b) h c
  (z &&& m) ||| (((z >>> h) &&& m) <<< b)

private theorem masked_bit (mask : Masks) (hm : Fits mask) (v b h c i j : ℕ)
    (hb : 0 < b) (hh : h ≤ b) (hj : j < 2*b) :
    (v &&& mask (2*b) h c).testBit ((2*b)*i+j) =
      (v.testBit ((2*b)*i+j) && decide (i<c ∧ j<h)) := by
  rw [Nat.testBit_and, hm _ _ _ _ _ (by omega) (by omega) hj]

private theorem shifted_even (mask : Masks) (hm : Fits mask) (v b h c i j : ℕ)
    (hb : 0 < b) (hh : h ≤ b) (hj : j < b) :
    ((v &&& mask (2*b) h c) <<< b).testBit ((2*b)*i+j) = false := by
  cases i with
  | zero => simp [Nat.testBit_shiftLeft, Nat.not_le_of_gt hj]
  | succ i =>
    have e : (2*b)*i.succ+j-b = (2*b)*i+(b+j) := by rw [Nat.mul_succ]; omega
    rw [Nat.testBit_shiftLeft, e, masked_bit mask hm _ _ _ _ _ _ hb hh (by omega)]
    simp [show ¬ b+j<h by omega]

theorem split_correct (mask : Masks) (hm : Fits mask) {c b h z x : ℕ}
    (hb : 0<b) (hh : h≤b) (old : Represents c (2*b) (2*h) z x) :
    Represents (2*c) b h (splitBlocks mask b h c z) x := by
  intro i j hj
  let a := i/2
  have parity : i=2*a ∨ i=2*a+1 := by dsimp [a]; omega
  rcases parity with even|odd
  · have ep : b*i+j=(2*b)*a+j := by rw [even]; ring
    have eq : h*i+j=(2*h)*a+j := by rw [even]; ring
    rw [ep, eq, splitBlocks, Nat.testBit_or, shifted_even mask hm _ _ _ _ _ _ hb hh hj,
      masked_bit mask hm _ _ _ _ _ _ hb hh (by omega), old _ _ (by omega)]
    simp only [show (i<2*c) ↔ a<c by omega]
    by_cases good : a<c ∧ j<h
    · have wide : a<c ∧ j<2*h := ⟨good.1,by omega⟩
      simp [good,wide]
    · simp [good]
  · have ep : b*i+j=(2*b)*a+(b+j) := by rw [odd]; ring
    have eq : h*i+j=(2*h)*a+(h+j) := by rw [odd]; ring
    have le : b ≤ (2*b)*a+(b+j) := by omega
    have sub : (2*b)*a+(b+j)-b = (2*b)*a+j := by omega
    rw [ep,eq,splitBlocks,Nat.testBit_or,
      masked_bit mask hm _ _ _ _ _ _ hb hh (by omega), Nat.testBit_shiftLeft,
      sub, masked_bit mask hm _ _ _ _ _ _ hb hh (by omega), Nat.testBit_shiftRight]
    have off : h+((2*b)*a+j)=(2*b)*a+(h+j) := by omega
    rw [off]
    simp only [show (i<2*c) ↔ a<c by omega]
    have blocked : ¬ (a<c ∧ b+j<h) := by omega
    by_cases good : a<c ∧ j<h
    · have wide : a<c ∧ h+j<2*h := ⟨good.1,by omega⟩
      rw [old a (h+j) (by omega)]
      simp only [decide_eq_false blocked, Bool.and_false, Bool.false_or, decide_eq_true le,
        Bool.true_and, decide_eq_true good, decide_eq_true wide, Bool.and_true]
    · simp [le,blocked,good]

def refine (mask : Masks) (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | d+1, c, z =>
    let h := 2^d
    refine mask w d (2*c) (splitBlocks mask (w*h) h c z)

theorem refine_correct (mask : Masks) (hm : Fits mask) {w : ℕ} (hw : 0<w)
    (d c z x : ℕ) (src : Represents c (w*2^d) (2^d) z x) :
    Represents (c*2^d) w 1 (refine mask w d c z) x := by
  induction d generalizing c z with
  | zero => simpa [refine] using src
  | succ d ih =>
    have pos : 0<2^d := by positivity
    have le : 2^d≤w*2^d := Nat.le_mul_of_pos_left _ hw
    have old : Represents c (2*(w*2^d)) (2*2^d) z x := by
      simpa [pow_succ', Nat.mul_left_comm] using src
    have half := split_correct mask hm (by positivity : 0 < w*2^d) le old
    simpa [refine, pow_succ', Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using ih _ _ half

def fastWith (mask : Masks) (w d x : ℕ) :=
  refine mask w d 1 (x % 2^(2^d))

theorem fastWith_bits (mask : Masks) (hm : Fits mask) {w : ℕ} (hw : 0<w)
    (d x : ℕ) : Represents (2^d) w 1 (fastWith mask w d x) x := by
  have old : Represents 1 (w*2^d) (2^d) (x % 2^(2^d)) x := by
    intro i j hj
    rw [Nat.testBit_mod_two_pow]
    cases i with
    | zero => simp
    | succ i =>
      have hle : 2^d ≤ w*2^d := Nat.le_mul_of_pos_left _ hw
      simp [Nat.mul_succ, show ¬ w*2^d*i+w*2^d+j < 2^d by omega]
  simpa [fastWith] using refine_correct mask hm hw d 1 _ x old

end A347259.Stretch

end

/- Source module BlockMask. -/
section

namespace A347259.Stretch

/-- The low `l` bits in each of `n` consecutive blocks of `p` bits. -/
def blockMask (p l n : ℕ) : ℕ := ((2^(p*n)-1)/(2^p-1))*(2^l-1)

theorem blockMask_lt (p l n : ℕ) (hl : l ≤ p) : blockMask p l n < 2^(p*n) := by
  have ht : 2^l ≤ (2:ℕ)^p := Nat.pow_le_pow_right (by decide) hl
  have hle : blockMask p l n ≤ 2^(p*n)-1 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ht 1)).trans (Nat.div_mul_le_self _ _)
  have := Nat.two_pow_pos (p*n)
  omega

private theorem blockMask_succ (p l n : ℕ) (hp : 0 < p) :
    blockMask p l (n+1) = 2^(p*n)*(2^l-1) + blockMask p l n := by
  have hb : 2 ≤ (2:ℕ)^p := Nat.one_lt_two_pow (by omega)
  simp only [blockMask, pow_mul, ← Nat.geomSum_eq hb, Finset.sum_range_succ]
  ring

theorem blockMask_bit (p l n j : ℕ) (hp : 0<p) (hl : l≤p) :
    (blockMask p l n).testBit j = decide (j/p<n ∧ j%p<l) := by
  induction n with
  | zero => simp [blockMask]
  | succ n ih =>
    rw [blockMask_succ _ _ _ hp,
      Nat.testBit_two_pow_mul_add (2^l-1) (blockMask_lt p l n hl)]
    split_ifs with h
    · have hj : j/p<n := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using h)
      simpa [hj, Nat.lt_succ_of_lt hj] using ih
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [hr, Nat.mul_add_div hp, Nat.mul_add_mod, Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one]
      by_cases hrp : r<p
      · simp [Nat.div_eq_of_lt hrp, Nat.mod_eq_of_lt hrp]
      · have hpos : 0 < r/p := Nat.div_pos (by omega) hp
        have hra : ¬ r<l := by omega
        have hnd : ¬ n+r/p < n+1 := by omega
        simp [hra,hnd]

end A347259.Stretch

end

/- Source module FastStretch. -/
section

namespace A347259.Stretch

theorem blockMask_fits : Fits blockMask := by
  intro p l n i j hp hl hj
  rw [blockMask_bit _ _ _ _ hp hl]
  simp [Nat.mul_add_div hp,Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]

/-- The repunit `g` describes all occupied block starts. At each round the
new block starts are the old starts and a copy shifted one half-stride.
This version requires neither division nor per-bit traversal. -/
def fastRounds (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, z, _ => z
  | d+1, z, g =>
    let h := 2^d
    let b := w*h
    let m := (g <<< h) - g
    let y := (z &&& m) ||| (((z >>> h) &&& m) <<< b)
    fastRounds w d y (g + (g <<< b))

def fast (w d x : ℕ) : ℕ := fastRounds w d (x % 2^(2^d)) 1

private theorem factor_square (b : ℕ) :
    (1+2^b)*(2^b-1) = 2^(2*b)-1 := by
  have pos : 0<2^b := Nat.two_pow_pos _
  rw [two_mul,pow_add,Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega

private theorem fastRounds_eq {w : ℕ} (hw : 0<w) (d c z g : ℕ)
    (spec : g*(2^(w*2^d)-1)=2^((w*2^d)*c)-1) :
    fastRounds w d z g = refine blockMask w d c z := by
  induction d generalizing c z g with
  | zero => rfl
  | succ d ih =>
    let h := 2^d
    let b := w*h
    have hb : 0<b := by dsimp [b,h]; positivity
    have flip : w*2^(d+1)=2*b := by dsimp [b,h]; rw [pow_succ]; ring
    rw [flip] at spec
    have hp : 0 < 2^(2*b)-1 := by have := Nat.one_lt_two_pow (show 2*b≠0 by omega); omega
    have rep : (2^((2*b)*c)-1) / (2^(2*b)-1) = g := by
      rw [←spec,Nat.mul_div_cancel _ hp]
    have mask : (g <<< h)-g = blockMask (2*b) h c := by
      rw [blockMask,rep,Nat.mul_sub,Nat.mul_one,Nat.shiftLeft_eq]
    have next : (g+(g <<< b))*(2^b-1) = 2^(b*(2*c))-1 := by
      rw [Nat.shiftLeft_eq, show g+g*2^b = g*(1+2^b) by ring,
        Nat.mul_assoc,factor_square, spec,show b*(2*c)=(2*b)*c by ring]
    change fastRounds w d ((z &&& ((g <<< h)-g)) ||| (((z >>> h) &&& ((g <<< h)-g)) <<< b))
      (g+(g <<< b)) = refine blockMask w d (2*c) (splitBlocks blockMask b h c z)
    rw [mask]
    exact ih _ _ _ next

theorem fast_bits {w : ℕ} (hw : 0<w) (d x : ℕ) :
    Represents (2^d) w 1 (fast w d x) x := by
  rw [fast,fastRounds_eq hw d 1 _ 1 (by simp)]
  exact fastWith_bits _ blockMask_fits hw d x

end A347259.Stretch

end

/- Source module Dilation. -/
section

namespace A347259.FullSieve

/-- Move the bit of the odd quotient `2i+1` to the bit of its odd multiple
`p*(2i+1)`. The input is truncated to the dyadic prefix needed at this stride. -/
def oddDilate (d p x : ℕ) : ℕ :=
  A347259.Stretch.fast p (d-p.log2) x <<< (p/2)

private theorem enough_lanes {p : ℕ} (hp : 0<p) (d : ℕ) :
    2^d ≤ p*2^(d-p.log2) := by
  have ht := Nat.log2_self_le (Nat.ne_of_gt hp)
  by_cases h : p.log2 ≤ d
  · calc
      2^d = 2^p.log2*2^(d-p.log2) := by rw [←pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  · have le := Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ p.log2 by omega)
    simpa [Nat.sub_eq_zero_of_le (show d≤p.log2 by omega)] using le.trans ht

theorem oddDilate_bit {d p x j : ℕ} (hp : 0<p) (hj : j<2^d) :
    (oddDilate d p x).testBit j = true ↔
      ∃ i, j=p*i+p/2 ∧ x.testBit i=true := by
  rw [oddDilate,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hle,hb⟩
    let a := j-p/2
    let i := a/p
    let b := a%p
    have eq : p*i+b = a := Nat.div_add_mod a p
    have hbit := A347259.Stretch.fast_bits hp (d-p.log2) x i b (Nat.mod_lt _ hp)
    have hit : (A347259.Stretch.fast p (d-p.log2) x).testBit (p*i+b)=true := by
      rw [eq]; exact hb
    rw [hbit,Bool.and_eq_true,decide_eq_true_eq] at hit
    have z : b=0 := by omega
    refine ⟨i,?_,?_⟩
    · dsimp [a] at eq; omega
    · simpa [z] using hit.2
  · rintro ⟨i,rfl,bit⟩
    have enough := enough_lanes hp d
    have iv : i<2^(d-p.log2) := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    refine ⟨by omega,?_⟩
    have src := A347259.Stretch.fast_bits hp (d-p.log2) x i 0 hp
    simpa [iv,bit] using src

/-- Only 45 odd primes can be the least prime factor of a number in the full
window with at least three prime factors. -/
def oddSmallPrimes : List ℕ :=
  (List.range 204).filter (fun p => p%2 == 1 && A347259Cert.primeFlag p)

theorem mem_oddSmallPrimes {p : ℕ} : p∈oddSmallPrimes ↔ p.Prime ∧ p≤203 ∧ p%2=1 := by
  simp only [oddSmallPrimes,List.mem_filter,List.mem_range,Bool.and_eq_true,
    beq_iff_eq,A347259Cert.primeFlag_iff]
  constructor
  · rintro ⟨hle,hodd,hprime⟩
    exact ⟨hprime,by omega,hodd⟩
  · rintro ⟨hprime,hle,hodd⟩
    exact ⟨by omega,hodd,hprime⟩

def dilateUnion (d x : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => oddDilate d p x ||| dilateUnion d x ps

theorem dilateUnion_bit (d x j : ℕ) (hj : j<2^d) (ps : List ℕ)
    (pos : ∀ p∈ps, 0<p) :
    (dilateUnion d x ps).testBit j = true ↔
      ∃ p∈ps, ∃ i, j=p*i+p/2 ∧ x.testBit i = true := by
  induction ps with
  | nil => simp [dilateUnion]
  | cons p ps ih =>
    rw [dilateUnion,Nat.testBit_or,Bool.or_eq_true,
      oddDilate_bit (pos _ (by simp)) hj,ih (fun q hq => pos q (by simp [hq]))]
    simp

def heavyOdd (d x : ℕ) := dilateUnion d x oddSmallPrimes
def semiFromComposite (d x : ℕ) := x ^^^ (x &&& heavyOdd d x)
def primeFromComposite (d x : ℕ) := ((2^(2^d)-1) ^^^ x) >>> 1 <<< 1

end A347259.FullSieve

end

/- Source module OddProductSieve. -/
section

namespace A347259.FullSieve
open ArithmeticFunction

/-- A word contains the composite odd integers in its first `2^d` positions. -/
def OddCompositeWord (d x : ℕ) := ∀ i < 2^d,
    x.testBit i = true ↔ 2≤2*i+1 ∧ ¬(2*i+1).Prime

theorem heavyOdd_correct {d x j : ℕ} (hw : 2*2^d ≤ 8388608)
    (src : OddCompositeWord d x) (hj : j<2^d) :
    (heavyOdd d x).testBit j=true ↔ 3≤cardFactors (2*j+1) := by
  have bound : 2*j+1 < 8388608 := by omega
  rw [heavyOdd, dilateUnion_bit _ _ _ hj _ (fun p h => (mem_oddSmallPrimes.mp h).1.pos),
    odd_three_iff_dilated_composite bound]
  constructor
  · rintro ⟨p,hp,i,ji,hit⟩
    obtain ⟨prime,cap,parity⟩ := mem_oddSmallPrimes.mp hp
    have le := Nat.le_mul_of_pos_left i prime.pos
    obtain ⟨lower,nonprime⟩ := (src i (by omega)).mp hit
    exact ⟨p,i,prime,cap,parity,ji,lower,nonprime⟩
  · rintro ⟨p,i,prime,cap,parity,ji,lower,nonprime⟩
    have le := Nat.le_mul_of_pos_left i prime.pos
    exact ⟨p,mem_oddSmallPrimes.mpr ⟨prime,cap,parity⟩,i,ji,(src i (by omega)).mpr ⟨lower,nonprime⟩⟩

theorem semiFromComposite_correct {d x j : ℕ} (hw : 2*2^d ≤ 8388608)
    (src : OddCompositeWord d x) (hj : j<2^d) :
    (semiFromComposite d x).testBit j=true ↔ cardFactors (2*j+1)=2 := by
  let n := 2*j+1
  have hc : x.testBit j = true ↔ 2≤n ∧ ¬n.Prime := src j hj
  have hh : (heavyOdd d x).testBit j=true ↔ 3≤cardFactors n := heavyOdd_correct hw src hj
  have cp : (2≤n ∧ ¬n.Prime) ↔ 2≤cardFactors n := by
    constructor
    · rintro ⟨lo,np⟩
      have pos := cardFactors_pos_iff_one_lt.mpr (show 1<n by omega)
      have ne : cardFactors n ≠ 1 := fun one => np (cardFactors_eq_one_iff_prime.mp one)
      omega
    · intro lo
      have h := cardFactors_pos_iff_one_lt.mp (show 0<cardFactors n by omega)
      exact ⟨h,fun p => by have := cardFactors_eq_one_iff_prime.mpr p; omega⟩
  rw [cp] at hc
  change _ ↔ cardFactors n=2
  rw [semiFromComposite,Nat.testBit_xor,Nat.testBit_and]
  cases hx : x.testBit j <;> cases hb : (heavyOdd d x).testBit j <;> simp_all <;> omega

theorem primeFromComposite_correct {d x j : ℕ} (src : OddCompositeWord d x) (hj : j<2^d) :
    (primeFromComposite d x).testBit j=true ↔ (2*j+1).Prime := by
  rw [primeFromComposite,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases z : j=0
  · simp [z,Nat.not_prime_one]
  · have one : 1≤j := by omega
    rw [Nat.testBit_shiftRight,show 1+(j-1)=j by omega,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one]
    have hc := src j hj
    have two : 2≤2*j+1 := by omega
    cases h : x.testBit j <;> simp_all

end A347259.FullSieve

end

/- Source module FullSieveInputs. -/
section

namespace A347259.FullSieve

open ArithmeticFunction

/-- Place the compressed odd-prime word at the odd coordinates and add bit 2. -/
def primeInput (d oddPrime : ℕ) : ℕ := oddDilate d 2 oddPrime ||| 4

theorem primeInput_correct {d oddPrime j : ℕ}
    (src : ∀ i < 2^d, oddPrime.testBit i = true ↔ (2*i+1).Prime) (hj : j < 2^d) :
    (primeInput d oddPrime).testBit j = true ↔ j.Prime := by
  rw [primeInput,Nat.testBit_or,Bool.or_eq_true,oddDilate_bit (by decide) hj,
    show (4:ℕ) = 2^2 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro (⟨i,eq,bit⟩ | eq)
    · have hi : i<2^d := by omega
      have p := (src i hi).mp bit
      simpa only [eq] using p
    · have : j = 2 := by omega
      simpa [this] using Nat.prime_two
  · intro p
    rcases p.eq_two_or_odd with eq | odd
    · right; omega
    · have pos : j/2 < 2^d := by omega
      have eq : 2*(j/2)+1=j := by omega
      exact Or.inl ⟨j/2,by omega,(src _ pos).mpr (by simpa only [eq] using p)⟩

/-- One equality for the composite word certifies all three convolution input words. -/
theorem sieve_input_bits {d x j : ℕ} (hw : 2*2^d ≤ 8388608)
    (hx : x = fastOddComposites (2^d)) (hj : j < 2^d) :
    ((primeInput d (primeFromComposite d x)).testBit j = true ↔ j.Prime) ∧
    ((semiFromComposite d x).testBit j = true ↔ cardFactors (2*j+1)=2) ∧
    ((primeFromComposite d x).testBit j = true ↔ (2*j+1).Prime) := by
  have src : OddCompositeWord d x := by
    intro i hi
    rw [hx]
    exact fastOddComposites_bit hi hw
  exact ⟨primeInput_correct (fun _ hi => primeFromComposite_correct src hi) hj,
    semiFromComposite_correct hw src hj,primeFromComposite_correct src hj⟩

theorem sieve_input_bits_22 {x j : ℕ} (hx : x = fastOddComposites 4194304) (hj : j < 4194304) :
    ((primeInput 22 (primeFromComposite 22 x)).testBit j = true ↔ j.Prime) ∧
    ((semiFromComposite 22 x).testBit j = true ↔ cardFactors (2*j+1)=2) ∧
    ((primeFromComposite 22 x).testBit j = true ↔ (2*j+1).Prime) :=
  sieve_input_bits (d:=22) (by decide) hx hj

end A347259.FullSieve

end

/- Source module TailInput. -/
section

namespace A347259.CappedTail

def oddPrimes : Nat := 0x804502086034402004002902090894800000420100410802800420080400110122804104000116100c80024016010c008805800a0012102020004c040021000040000248001100001004140000100840804001828008000b0814086020020034410082810d06004080100010104034010084010800500886000102400130022096020880094000810002906084010090400000120090984400082500c10814802020400c30100002004084834880922080080400190112c00104420102022080010034910100820000082980c100041a40801100100204140040020028200140a2080010184180402806010000000002812830106134420016120800010004010000080120880012802086004402002822c201100800001025201000140108220200a00220025001820b04208001001204008860940000240a0410806100100010802182132020004802004c001004008040028000805b0020982d104021000100004204220000841040001a0080c12006000004080822000410d00180822090132106020030800100884080402880400504000890000000022514800000000c025244120160001a6090c300001229044800900008104241304128049100801000029924020000208340860200a00248008844201000040009144109004200b20860020060140240041105840808121840028004240068128109021348008000204005000900100100841240008105028004200961005000044940860804204220200200820004000004001005304800208040800005a00008040148000801800001000000000804240008101224908a00108104a6400800104032c040000021008329020000040141008020140840140104801a04201021000200a4084180530004510810000902402010800184000004190422880122900110800010000000500c001900008a20840028124009a0024410080002000584012004c020224908141841008001940a20000120060240209024005800208901004105865000921029000200204200040001004108008040300000800008021000044000208004304800300240041201220208021120004000208820040001a00208a40844028200840948801100a0010814800110804024086110132180020c00800500902410400000c20820100000802902100480800006022400000036004c101801000001009300000300a0100020882080804912102802004010900410d24180800804002822010c00082802500014080800522002590024810802084524480110000400110414014002800104014900800824020000006102004080884002800020514882094c000200900120840200000804040004024060000b08840205021048020900001004a0402800500182024484002020800100092810000506100022110100c240200000824124060040800901201200108008940204000200b2000400084010082186010504100000000100500020c30094800c801004000908020041008a48104024001048840008300021a00808040109804208160024208061000900104004a25800021048200004100860020209040208008000000021104008820004a00000a2000502800080c06004902902490004080102184410420804030800184020990402c00004804102400c021248120124301a0000c80812910004404816000500c200800008000024a40008308900020200b00000905000000204300941020a2100400800410424004ca0100800104080012104812822180800084120026020832010800420000084800c30900020c80000402000410884804c108820040908020101a04840000821220000040040801020004100101800020040904208024300001040a0804022180404800014800426080002104410100000020100400406084010000420004410004980902800414002812020080100080106502002100002082c20002004090110102000000884000820022110080800c004020808100149124a0404026100810400024c24100100520430c02910400880180810000412902404800004002022080000884402182020814014012004414020800110d801040348100009a0020410104010002504080800902800400020102400022104806894c10504090802084002820430020080802480030400904002420400402004c00c865840200028009240004141021220200100300100020a60904240000308004a00060809004800b00140064008001348009008200040008300020100040a0080080c101044000040941124001000200160208804100060005108841048a0010002422014810106420904100092004000082020492184500800004012010500580400402900120c000204000905304801100140040020204008809040000801000a00040000824948240820008040000a4010932002000c020120020000a0000090820802080084892022002404002006400ca0504c00012400820084436006032c00080802000510504410412182902024104400100420804010c240940000a00340100020008024840a00100120000204801849229024848028805100a00b0020180100080030004802c10904084000906120400400800802410024424402104800102480032080100502400016810100020510c040001020240800a4800422000010090810002d00100804010420c001208321101108224b0c04002012024410020800000084420804080000804134002182000182090c30102002080020802802800084524410000000802410016002000000000000010802426480414800910080020020012120502004484002120820004406092020184000032800d12004000490000120506580030090420002410002884110000030020180002180184c10910020402104400000830004400010000c020a2000836084d008024100a40005001000800200140024a0190080900810880014890000100182030410180c00184080c02810902980010084000030d024008040000205821000048801108a0180400900910002020090180100482014004814400004420022110400820010414080400124004820084812484180002192122000480020010800102010030980400122514c80800c109a01a4002114800800000412000432402400084000130100020c220148104044844821001304000b0400100000020114c908068004a4020400012802004080026002900000400824090130004480812006812020000400090500404184000110102ca0434010104810802080c82100012100084c30004432120410000800c021060200240808200844340800101008040204240000001a20000100100304041008108000121200800800841008000840920048220a00008000008000001900029001221040100a4104400820000800800000020400400002112080480082000002804584010000820000580030880120400510020800c020020204009104201801248020824004220008020101100200204840860300204948048841000801204220001024840200a21020021001844108021024001100028944300020a0020800100084000810000020424004030010c00422020404890820ca01a00a01124005001000208964020000140849920208a00204001008021a04204200000024064008020945004000200200040028241a4004902010180010034112020902000412004020104100400810110022420080002d000001008028805205244204148120220041304208805108800100040820020204104120120000040800000028121044944a0000c300221008a4804c104020800000000120001840840124200861a00b4000020582000482180400904404092114000004000000084800904110084014110104010c20002120400084420802802884110c000121200000100001068008800a00928105008844208861020120261808100800204a00204260000220004300261125228800008a0100000182430004884030402100820806800800010814002400102010090880c304801800229000004800040a00101205820248100044008001000801804105004040200044100000204020000205000808360045000001108028048300800200800909009040300208900228a2000000092000c200004a09004120a00040200800125020000808009000a4190020186810480404004902910c02014880814102980110016184010c064040800040120800204101065020061808068005121800204208000108a40004861100204000000900845224a20000108800300221048100060000a2080420000c304244000b2080002500400c200829008a01000801008204001208908804005021244100824201821a0820802500900000400100c12800000020810120402000406892900c80430022000d00180090804880100022034804882400404100000002410100020030106002002084810090002084010c12804002880004004180c020000044100004209801004060844101045800000140028824a08800029200220040000848320244008049001020841004001809025821100308140201024104809020208000a0c00010000106034024100110122410030000430104010000890000c244800829028004820008a0004020880100486802410d020008221104101844a04160840008204040b00808220225900209140200001b4020080400102104020082020c001100821120105200240028101100a0400480100c100040800100840204021a08021008028204144208100101040900200040004801000848100001025a04221005020044100300849220244900a40905004800804260108208040004020900028001048041800008a04048141160008a21004221001021040800b4186000120400084004910102110c121161200a0004482802920d80084810080020100504014000400c005040820024028040300800005124000048000941000024000201021000a05240000100304020200249121004000200021008100005040221008021240a0000100c20102010002894402122100410002030404480000110410c040100a01004008021208020024000841200000048001020800a4000120c024148200000300205b0804082010ca40100268908021860a44100801020025300168164000020800808005020a0014430100002822084024000c20080080c02180920400414006000d30800110400810422120420400182030124100c808024021240048040808121204000200041221840200368100008200200a01909220041848248044004000000840000001800200800121000860908821020000004000248901005224304008041304241000261020024061100141001200a00008800804008840004020149009200100040009204004140028004020020300000000004205840040820128041100001020008200340068104008004a44300141009000808820028008044000260001300a6500c10092820080030404012120000010c100101025221004021008200000040820001121224004100005100200808120044204200808229908208004000001001121000200009041020800204000008204801808a2810000000030400086802024004094010d00504400810014810004180000810030000084c84812522c20114012080810002084c000020108040204820844209005800860004024001000009801024004a4400000000802084c240000028000004948820100260000800108100800044140840004020008108944220041800020920004a0000420010422d040a0024082000ca04104041048001820040328001120044308200840020060148000004300801a0010800102800590086802420d021240a0000520820120010814010000420000110800100080c000860200040840848941101044100201008100a01004801001004840b0020802002c02404012810030984024820910400106414402004c005220100128840020024000048100220805800821820300021a0080080102800030c00090000420120030002c00124020006000110022014802010900400480c26080800884000400080c00984100890104022120104002810800c000040100068020a2034810180030900080000000420004000032802010484500400882110c040140940820001004004800048005000200000141000844840040800200041808000140204220004361801000004200001101020001000140840009204108021800200000a4000112110020090034104d00902004880090820120020422186900404110020012402802010000180020420010092014c00c00100000900d008000004940041208004048020048105024b0020984132c20090000882020400130010182402400500084990020084420890904800086484030082910900110010810c024a00004221060228841100000800201040840848804000025148840044100801a44800000001020140320804021204108a0804c12020130006114030420424002000022d001000208020029a24204009100100044800908020001a00840001000208000000020004004224a0800114800000110000892110c060108040121000a0420880100800024424020106900182004480000c024000140120000300040904001028328201100000100228800000b0810520502400014082400820400022100810080410c06100800822000004890020500000010800012400110404000800504090010186002100420404090c000a4004c200004120800900041000120001800920000224804804008840300240000a20001101820044848005000220040848120000000200201021028840004000828104040000928040001860100228101100044a44a01101221800800200104004801140808040105221a4000814c12004030000006c000205908040000100264808029140108000a04009828001060044241960204000008121940200841800200040120a00b08840004100204048a48040121240000061108124a40204029920124001040b01801204a2430000080800804024c908045121204100a2000000102110036000120406180410880000c000a00048800220800244109105204a20104100044001a21a0002010102120084000186020c200008100109000200808248020124200a40200804120040200001840008200100928040001a2104000916400900430402006800906000884000810084180004110022480034406100000006180c908065000800308000948200225008801044008240a00b20800200044800008808100845104000808220245000820824229001204148024008804100948804008804008a01064100040844200008109004000100808224044200001008000001804a09105001020844048160001001100041024000a40048821040100804b40200820028021108100004101040908241108220001000860000200001804101001009200204001024104021000020108108004940061040000200040a48845001a00000041060024800100048908024020108000945001804248000100209024a40000100100804108221000004061840048100300240808020060320200340a00821008000040800160229004008100004204a00800129004000204240840060021205100308801000021208260040008045940a0010932904100080100020c220340020848004200a4090800c000a60108a20068000020140000045024224b04001121108a44a0080100800c021200208000205004300001044008860048028069021200208940024124041108208004005a00900000840300040a0082000012406080014002500820120080190c20920080012004000124000c040844009005148100840200a65104009120000840240248904301000204a0180022020400410810000d04000490910000006004804006110c020808a2080110500410c040849024040940021020028000b04b01001001224248809108000205008829069001800b40100800300204008b00005224040800041100008001904800805120021008108061204024208040124000220240828045008260044001061229040900a20848101a6020432000810000030422010800582080004012020100004084080810c220000000100000220100061005000025808060109304a6190006002900480400006880402d060208000864020a0110c908068100a05044009060100000348201029204040100308844020000200108001004800000200108221001940100804200004248900940000021a48220048101800004021000101020000b00100300a4000014906900000420000992802580184c20090002c021000040064000804a4800100000006004820000412500004012894d020061008048060028001b4004000410080004080196002800414006000420d005008a01000008224340b20061200040148020008021840800008040000240904800100208840800040140205000300020008305040000028061008020008a0084520c024108a00000001040100041000120800204041804101800300b00121020005044121900205000844000060020240208300820024000900200148300241304320001304001804048824008000140140861008004108020148004000008a20100001a40a08800820124221140860800004220b0c101040200000a0424800802086120c00812100020100010102400c24000490104d008a04204000024020221940320144100824000049049220244200241020100000a08341865000200244001940000a41000100024000044a4c10000000802400800810112102010c028020128801200800005101861a4490104000420400080012020000080800900800006084cb2000502904180000080000404420c240109104040104220108009000100008045028204300841800105021040108004108020000360000328061040920000224800000040900304800100a0182100806004080914422d20400c841004001800204000009001000944001800009005900040100000a4030c10010800084480002000812c820b4010810022522120490100800080104092100410080010c821024000000800368000005240100249040120a4124026092822082010420002100580034000090000080400820802800084404cb21008109020000208845104001004008940220a0184080192420002030480080420100420816980020080120890000d00904020c060801204020000b20001204804208020821020a45100048901100000040b0804002420000000910030904004000100000800404020004c00102400082010d20502030034996000800400002100912802010000896000020104800000820902124c120004009040000a01828008001140128144220a01a0010890802420104400802010086000080080000180400804106020924400c108144008804008120840121025008100100121025a0012106922c004304028001209020100808025201804044809020301800244201005128020040020065024045008340004000800208008868100200800a0090100980130004004000422004814900000404020412000000100000024002822100094080880c10180590c040120100200804a0000c20002100800810020002004000002820c22120c029001000004900900000204200000a40008105005000261160204204a0420112020d82090800802502800020000110c108020008b09068028200140160049124001800820940120041000221021000800800261100205000840808904020a01108069808001001000a0000100102090480086420404080822004d00020010800092130404400006112800906024020180102980020006004c00c00480080004010920090884004530824010894000510100520c06000100800104424000812402024880114000482100c148000300a6004010002102100010020104802124084022090802180000410100112020520080090c304020248808000021024000120844005a0420420102500080020882104932400500012800020480110022010130820024024080502104090c80002402522000412090400822480000904c12080004000100910c200148228109101060a08300141008000200208008001041008000020021020040128040000021040300104101800008b41820205260100008008024040104228140000a0480000800930000024004012000420404c00886000404400c900061008040a0402084c12c22010002880100104190032810000c00490004002c02002084404982420802004080000030180184402100d108840000000000324220000a4000000102400800000000400004026812112004100ca0086400400030402016030004404c10900002902010002004530106104804000410424100c100028004001140809804100040a08108161000820200000900000a0120022804410024430020000402804400090080d124000308000068020000104a28009024001b4820000120000000804112c008841848808000020020200a2180c30122004084080c00400000036002030080524480012400d020044808024008205000060008000a0100c02006000120080830082000500000012810420024110c008800024801100241000009040844140841004000204828008000825040800000009020308801801220020940200800020000108101041100840000221121204041a40108820004800204048060201801004a00105001820808060000001241140228800304200a00141029204040a0026110000900130c20010000000034880182400404420c120025008a20208800041100044140808009001064000020800300804304000024300841044a00040205a2010090810010526020880812410022480002004810d000840a4094820004420820102100020100402880002d80130010810002100004c00806c00c00500420016000002414810000d12002404092000c001800800240109204204040820129208000b0800010000000000004094800820084ca01005020244a0400080012420400034014002086400420880102c04404000082820804030c00100020900010412810030000020000804500804084810002420404000094014020002520c00800900000030484810422080010c040825009a05004008828001241a00820001008040044360020008225940200100025820100320040120241100040000301001a40008800200821100821020105001200200108108020844101020308040008b48000004020104209141024a0104402012d204860140008900200004300941000200860808109000120a4014090104902d02000814800c124001a08040801304a01a00009805020020004808040209001004820808105200240800048020a2410030186c209045100100948201860804240100208200900201028309040800901040005824048060804008a2400020010100800080006100002d22480812000422100180830080102880404080012910086100c009900000005244020044100840208b09028001804800000004001020800a6880810506480c048928020201100800008309800148000965024200200001844205240a08920020108020048841048021020800a20044000821b00268120028040840001804104000000b08140000a2000406904400482120010906802080030016000d20802004084014500400080836010120004000004800410802134820000002080520800090400502404802002d12800404c20102120000100016810000580000014080000884020480902002c02010884002100080100484000810500024002000410120010484002002c20510810004012480080810816102000090002800020800100010002022900504002904430020100490100410080004c06100c320025000b0080810522000004194830c004200029801004800800a0802500402024812010820006000400000d00884084c260801208044108000101025820008029000308241000800900209061804009841008204100041004009201000029025000024048140805201000100a20845000204004109940004000a0080880820406184034802002120404884012010824100410102812084024402004000d044848108900120004300320128300204044049800120020004300900200200100921024000060000220128001260344021048208020100240800021a40a00049001120a0180484000c120840104a08144008a04000900060000804248020008000a0410c00004022000004080814400404030c10004900480000024100100180014430012100102004c008000108045a0400902402802410496002802804180004090c10004180000000900484084022100920480104400186002c02024010010010120000012104c00080024004000802006490090000902000580c228060200800b4420002430400000820900000d020200028148104025040120021000800b00a4182810100084026004420106000022190100ca0100084082012500000000886102420420090910000900584010814410804420400000d101020140240100220a40004201108308804204840028108000900201100004001244041848001020a0c108004120800100a20804020000008008100220a01104221041004800900040109009040340909100204820000000120301221800128009000820040860021120020008220004200001204069001300004940a2912010c001104208801009a0120494002030084024c800001009004008000021220000148000808201204800301008108041340a28000220060000101100008224140800068001200a08808100129004a0c00102132000480806880400080030036812812000124400990d22002120430016500102100484880010c020844821104109040b44041800020200040120004020040b00000840008a04140268000008020204140841024805204809840108241208900048000060040800009005000140040045100844000009100004041800a48000001020344a0800520100000c06892c204800800020108100020a0026000c00404014820894112400520824086010424404406800000002020810110422000514012810000182504c801008000024804121020000261040840804204861800100141224800040200001008020004800921000204104000140208804800100068009064108a2100130520400830010c200020a0c10006000000000400080122980004004110000800020004890c00082524002102110080424882182c208204000000000000040900148900108204100821025001041248a0182000500404002116400180000822004800106084000000400502000002804000002180000110020804420484800020484100094080100ca0000484800000422000820110100100030c840009104001000068100105020008221120200804a00020800128000a00048900021a00044020144104a21240208044000000044000040128205108a0004520082410820810830404424004182420804000414002000480104000116000506020c209044020020b00100040101260940848104024241104261040200a0000004910d02400000800890000020014810082c00d02104080002c10120484420082520904590024800900400400c24100810004500080000020c001048240860000021204001820200a01840128160109a40100a60001104004800960001300804100240821108201004800805025020100901840229004004001000009a2004022804102024090082000d021020008228109201024004141108300a00100840128200041800800940000a0000410886400484180800114010800494802080022402000022004512484520012100800c80034026980810500004c10000120802414c000800000260a4030002910184080890002820000010000094c02420400010014000804110000100000102120c20810522522400486100000504420810102900022410426002002102490080884c005800200008960120200a00008808324000000101044220a2010482910430000424c109100008800140b6000800800000806004000100430434096000024000486002d02006100400000000000504002014000084000c100005008040808000001024205848100148005241a0000000030080504080802400000100810004020400000080912020904000090110400824030420004402c001100308041005000a0832082802080180002812910084000480102102922400802006c00c260804020108101204a08921060004004948060004200020a0820906100000400402810530d000204a4100400d000004800940200800044908000001000200200849101260800348008124a6500026012832880004480010000484000410096000800430880184020c021000220068029000808000845108205800048040000860200001041200044000808004000820b0404004400820530000082000080480820800c02002004006000d12104404000080800000180834014020020490022080902100034010084022100100806084410d260200901021000020300a2102100004000002010020002080c24810910ca01840a6110000080034400894000882020890800c104240a0020002400182400000084c228040108960101125240008368000100041204a01001201000b4890900002002114812086000102484090802100082094014106422000084002800410182420402104000804514004000800400030024106102402010414800420080400c220060020204148340000205060008020004005020904200048020805300a0100c328041944048044001a0104410110400000420c101141120040808020800309000800a2804022402420c06802020024420000082002080104090084100420414880182c00084580430004900002004804100100c06494882004c220240000229040220001204828025308820040900045001200304001008000024a4c820005000a00000041001104024008200801000a05800000940020040a0426892800080114c24112000900104410002800400020420810010822424800000832c26504092010820000010002882920000410424180022800080c00004102c80120002092020002124022004000084024410002822920080000800d22586090400810002020080424980510084020400000102400420812116c10c805000228100100044100260820304200008020044100a2030024094010000024002100000804104030800120920114094900c30002000cb21100020000300a4000820520100800010002082010820006130820090400192810004000404994500d805104121048004060000909020100264048120800228004040200101020201904040009220805044268024109020a40009805200a0404800890c200804000200000100a00008a00064001040000a4004010020090032102012c040144048109020060948000940008004308040844208200800800001028004004900000221200900060149324845804169100004800200040805004000208a4010520000000c941820300000804008024108a0010ca0182830400110000010820186400014816810024424020090112104080000910420402000402004010002100c80910402880014004000120902480000890010120090010106030004400426082d008020300101900224a20000820024005861840000108029a00808000808208244000160048100040900209049024201040801024204060a00800000004224308849140001220208220004020000a00b01021008020040368949104021000221161004000204048005121020108b4080400800014006804010524100030100102024004002100810000194880090d104a0080800080800020080080182520800110c008020009825048141048004020840020020001004004040004220201000908808200204108309028200a01000800900008000804040021208000208141120204200a04200000100064a00820001005041008868048100260304148868204804a4082990500800000000012100800504400082c201a6404010010400884010012104420920180080000d104801800140020204001904a0810422c040000b41040001000100121040108844044901000100860808900068029005940008008120a05208040921220805900a2000800402024004110000420000086882c20804024880114c00802010c00080000504004014080102104580002002810800510484110010082084020882000502500412000c000240200201104100044800061040225201140128144101a04200020001304040200000129209800940241024224020200001064001a0480000806c021220204060801100040808000849204004800240041120840044040804120800008100004021a21040101904209200808800044020024040960801309220040808045220020a0c04012010420010022002d00080110ca00160000a04100809100204000208208048100820800001009200005900000140105a40900120900000000044808108200060b08a0182000502010404080030c004840901061120800300201005101020008160008200005204300169028841000028008008801804340824024021108148008209240800201008020a0404080000800422084034080c001a00804021809128044300828020124000004000040009a05004800820301801808009161028000804260009000244940300901104a40000220128000000304241000124800a48900861024a0004804080810180000820112000020414434106102100190810800802084130024002010004010002180522000184404006500100010400802020d06000c20000800980010000084420406404086800822480120004000120000190484002c224000800a0810402400110c06086810c02004030102010124080420080c20d00104826094802106190000002920ca01040828000321020200048000008820000929908000a60200801168000800000240005000244900b00101305040b0430000900820114000000010180020400000120002020402096c009060a00900008009200048a0100432404100004800d101a01204161120020a0084002000d005000840a4880420002000484086400080100c301064021004000041808220261148b0014420004500c00880030884424084002110104094030016000400124092014030ca20248001004108064000020809308020108820905101204008020020004804a00a00800004020344008800004a2000002900800c860804100060001a0030024000d308064000000100321000900000041220044a4004002012c00120820180420482100000800c304200804000040101a0480c860841029040000a0014112400000c208800000841a4404010030002000c14092120c00510880106000084100002814d008020048841060008040808320101301200004000060120204240828804329841000008824029201200800040205004848108000001060a0820002422904000800880400102480430802030080030024110002480100810106100002104086016000c02500020014c00924030094182030104480012880502000100c32000002420580022990000800090c108024008821244041920208a00048a09100108020040821008108205840140045104a0010020004000ca0130080110930104000c90010422c80410400104410c000200800121020820a0010006102906190820814032086410010802800400000080902832c000300808001008a0004496000c304844008820005109a00240200008320024048220800221804b00000869000201044220800020001848808044220800148100828208064800301109109000040b2100c10504000092800020026400c040848020804200a01005200820300a41141001024004108120205800200109041000224300120040220020008a0000d204800208140940108a01940041024304041804141040001000104128008009060000008049020220840060048005004840800800200204800321020028a0400002102802c84100480810120020410080980000c82100020002d029224004041801105200040a00004025a6110406104112800500400000902006094820084400c024244829148004200048000000108244008861025101201100228000021a0580400900000480120422800d30002080090180000802404090804c00d000200b0104c02180084400004020020494082014820180130406114132c000100001024121800a0c808004024800000101060000240a08000069001800b40240000120001948340000001004800208100208241200a6080000400024494010102082000000112410420100402800412024000ca01044200245908140008020200008128920000a41100a0890800402034004010022100024c800024100001848029000120260004100001300020040160008204061000120120004a0004480080920806030084184500500020802880000580504c221008001004840121060228020048268840000825a00208001300205100041000021040100801804004205008109864300200840820008008004a4c860008100024000000145104244100021021020001000200808201820208900000008004008068040209a0100490000912080010802000810c04090030000412526420000106032020110086082000182100800016400902424814806410004020420802c100044200000061020045048820909004860804108860300040000a4880010180184424100022000110482080020020484000012510804020082184c00c00000080090422504020804100112c801100a6900112182100010102002482100000002820984400400814d00006010494002d02820180804804422482120400800822080104000190502484114030094120180424402000c008024000920100121800800221068109045040800801204201008200821020040804028108328001a00340124201a21000160148000841004329005021224a08100001000200048a00801301005004268849308040904820101225800108208820020800100808040105264a0800012002002020412080000000104030890400024400c06800802080000004000010d820004848125004200308040140009a00008801141120220108b00000200045808a08048120040304060808000200b4022000d009040a0000090120820404014910030000504412000c108220144a4180022124180880014c104000008361008008a0404000802822c060040008944001a0020c10084010100020090810910084400482100502000080012004822086030804000902000180020910400d80080030114022c005048009004008004048220021001220800a4006120900000090000100004490030180100c004204069820200840904a00800001000240020020308005004a0802802004084086102030d00000024800812084400c028100200a05100041100305020040008820220020104949044000004204809061008040248120800004001000928100000801108040101028241000a0002c30004110c000000021a20140068144309004a04820020000a6034800086810d00014000000112120000020894032404410080080110402020800902120100410c90004c00d844a48200021108800800a4000800000010802810400500000020194120020024004090022482084020182000100120800190010d00084c20016002880480420004412924414802000800102190400000002080120420082400880024880012500d80504402902820806184402800800022420484184800404000024000c000a0020804804012404014022090502800000080002002122410804080000482100800004d00004490034006012022490800000400102500004104000820114020910100900084c840924000a0010014104420400524c201020001040a0880084402020110880000c004244000061841004240040a2000002006084414014100082000880900430404180020000012822010482100102c02000016884120002480814000110880580080012c10400034004892022800020010084400c240208009001000a4004cb0002d205000040268041101800b04200908108a0084000000012102110480100500920020010992c208204848100001100824b40000040228044940000041024000a0414080800080104484080900404110480084122100530004014430086180ca0002810986014c24002030120004006090902000480806000112804580000000920882180024102400120420480184000520420010902012886000010004010404500080800100002410000812930004410480002020004110c00004020402004410000c20000104000012800024490012184120d02000824884500422480030800002824400000800000102000804104122180410890810020102500c00012c009024a4434002420504180004000410000120000080022000100080010c120021140b00141000000008001828000044a4402106100124030c06080010d024140100149201040000100008004041b00020024008820108201904208801008808040104000840301001009824a0090086d320241100320108001a04108209060124200804848021104040008040064025a0010804194030480420032100802002014410004000106004814890032004010010804000c801900a6010400884180080800022400100000000810420000002810c028024148340800200201908140800005a0110402812010400580000012922c84000010084122800000004900400820580c900040001a2090004184400000084080800d300824000221140208204b0004802110d000a4890902100c00020486902c10006024c22804000000000ca0000402502094012090032120080c008900204000104840108004020a44249141028820240120000308801048b01100008204a4c801065001220800820000300004008309009004005204a08828000021100b0004400480510810804400900020090800900002090802006010802114024810920584020800180022084484000010110480000400000422022400092984000100080480900400020004c82182012022590000810c00404180802082930084034480000d308020040040120021201100000844005221808100068028800808821041009000100000809320020804040160004a4000082800902c000340308060201024200000064200004200020045009060808940009124000000308108200040a0010114010c24020400892d000060a00201020001800044800964005000840a08024128000104060829028004040128840100a44008100100228001b40228824120061348101000004204000848004108820044121008009864004821008300065800a00940204020304200048200200900809920300000a00248820021004148820040100a44a4c12002900082020c140824000201008a0000010400100816100802000014404000402482024084182122022034084104400102084022800c10906010010002402420400020884100000430414100010080094080010100100000000884002180130c040100001240044028120021260a0400184c20800484880880800000580012180100c004200220004020040a0434002000400500092880c109a45040208069100a0030ca2000420000400024084032004180020880900824510402802030100120084000120c020240060140004061208820040101000a4804000010d04410812000512000180410082102024420004910122102000020110400c800304100844108224008201129021a2080404000c224040800220009120a2080c001849100800a4086100100182004c001024001220200128800200000008a01044029040200821009004024100a0890000104010c240169000844840001001204861104b0800420400100490184800d025000109141020040300b6004d20c20510004000402400480004002130c244800200800020000000800001220a0404002884020100420002004812000420000180410126484090014022484020430990000ca41a4406112410484034814184020982430c040104004260048200161029200800a6000100000104010090920520490432002800c040140008800008841b4880910002820000400100030c00180012100410980400016104400804000090090110482530026806812020014000100022184090824802400422104c80000000006480022902c001804208220029028040000340100005841908008100124841240060800004040a48101840208025108000860201a21244a2000100002024820180500900180000800802400020802094822004120480000420002180034810422082400c04800800584480c20106812026020000180112000004012800430480490014190830000024482182810000020084816100820510882800010884124880800810004004410004502400400020800c00026420414100132024004080810c009841004200100208a0100c121108000844048100120001a2490c800840300200800960800004000900008008008a04140201121001000348201125024001204000028209a0080420012112004010802104800000180000800410486020816082810884010004090d10000180804112002500004802804010024500ca0800012024410036082002002104000004800080590c22000100080110000800932180080494002000020014484100c200804240121021028a6020090002120422000026004420426000020104000480000426100912c80030020000000102110892884000c000808008020120220200941029205020048968004120820900228040124044a0404010130c020240041100204004140828964000240008a0016400120010084086d004000048800000205a0180810082020080010020080d101020a4000980420182010814910810806000412100402022404404000102004084022000c10500000804180020400030020800422800120430900400402520c00100800180120410012400800000022086412020514004080110186000416102002c200844229800020000a40840140008225140140060200800248a08161020024000821040101000000268801105864004149021024805200a08121228041808208941001a00208940124301020000a0802800100004010080030004084004804910000100022180110000584020102400800020804982402920100c100864008a04000a2106112084404080180420d005900048109200244104008929000241904801020001000a0400000000d004004801008100004200a20041009824944000069000020900128140200200100128048008044004001009120821108800804029005240040108101045248a0000400800004414100830026004094880502180100c00100100024004084080c300000900a4890422520024c10012000920020012800d001860348320848004020908b20100021021a0c000800100a04144048921001860904849100020020000800008000061000021108120000100800024008224000000800101200204020101324a04804068028020800108b40120204020204109008004820800008148020064140b0000810d260040908004104800800140141208240000868029108020040100024200000004868864208244044a0014102824020010182410522100094004002504090800904020480024426002102080030430900500c02104892110400d800040a00104109004804060804308021048160000301005b08200120308040000820904101841200b00044008021104801108000040000208160000800900220025329221000000901321245000220160120040340068801104020a0c10014000800020802104810c00104802900912120480806180100100100012004d02004000c301008300040004820924028800308040864001a00300049904005800040328048000020140220845200001000960040300200a08000948004000040a0000510506034004002400920410882806000d02024480912010020410892004822906084824010d200044a0030080100c24110402800002104120404010020480100892084010824100000006c001800a08840069001024940008944005840308008008000840000a00920124000944101844205000008020840200000a0800812800002484424002030100114020894502080000804184022820590024090120400100400090502020014006102010804420430000010106420822182802524080092810c200020808028828228000344009809005801004841044001800300949108200865004008009100040840040864304204040008908001024304241040204001200a48824004020108808860200800044820900005040000220164008000a08b00000124005008220144101021b00128801024205000040901320800a00a00101201821008001108204220840a2904010004010c900068004205000108108225800100228021008000904040029000800804a0180102c024144001044008201a0482110110820000804002030802014882080900400530022112020024084484900422c840004a4180000c821140168800100840240320004000840a04140024321000008208004220200004008020000001100241008209040a48100101020024348900000301a0420022010c000200044161860000004800a6004112126010024102010000420400882800c841004008825000025200148004000821800008108100a00844840005004020808008804304801000060168000a0020020090c000040908100905029005200009800004001004100060101000308020805208000048220041220005a0430982020420400482810032884100484910002102400404086020026180820012d00080000080100c22c004908200801225a40904221008120200204008108100060348001804204000000100828001005a0480100510880004c000040104000040b08000205241a0014082020884010084180c00500020c000004000200300100824204844800a2100100184000c201048021040848028040021020800320901300840a40040028000020000108060201001044821900300004a0000902802804404820182c108020000000844004040208068840228a0500084180c02182100020886022402504c00100800400100002006000820410830180110806500002010c101220800269008108004200848000204000b08200024008a0500800016810506080c821101009244204000049024241140a08001020060304300009000001940240805329820848a4100000ca0410c801160108220804200108129004008801040020245840940844205024a00041000004200204801900121840b0424904000d00404816012000400084032112500802034c000845220261000800905200a6010012010822c040000228109004041000840141000a00000040140100200044000008108224008860060325041900160805101a24008208921220000000a0102120182080c10892020180510004002020080000090012c000800200b40849101040000120049124841100020160200800a00860120104060840100120020200108101848100045200a0800800020490490104c20800100820084410006180c04100112080004426100c100001a04a40805000a0000086016c00022180090102d000000b4484084010c240040800101100a0110c121048000804040020809104820244000141220821200008104201241204801000028800844a2002420904114012014030104000c10912020800120020180800000134c80000400d200008101820005040004100068100204104801848020040900320908225024b04328000000805000a0800c304021808308124209000240901808009a24000020120008020a0024102000500480824000400402020420906112480500400800000d00030c108160001220304828860005840004020100100a0484004002112d20004834000c020240804300041104844800061900000000848801004209221340060800000044a4c20800400000400026082d10d06010002814820420010420912800000400424090910180000c008004228805148048024208000200100041120a40200000009000065000b2090d20480110802884810c200b4402902012c00180424882100020524082002820500180412110000184414002000900020100084080922082410830116032024020000810112902104080104102c80014012106820882000c029140008064840b01044224000000008800101204008020049204a00b4400800402006100014006400002100480010420022484012902402002000034180000c021000900844304201b08340960000804104a0980012400014800104100120030804802000c860040221040020a6014882080800804590010800130180020404100020084014026002010c001000a0010120002404404892820084004080000c009020904240009221200140028101020005900240001000204200021029020860a00100944009801044100904108000048a0110c020000840820000001200800a00100220205008128068228045200020129208800a0400180420c220304920900008844208000041020020240260041020245000028048221841a04140168108040900208124008800008109100000021140860840005024200021024100000848801841108201900848049121044004260801208200204a0082410000024490116022420010810000000004024c020120001224140000024008244840a20008101000000141000028201a0080900422402010010084000402100486800030d220000121045000240a0806100d02802004086080800026400410112002000500424090122080090c34092100180100014012c308000800009008121a40004140828320004100220940000820208201800004004a00229024004040b0800182002c020240909140101a05040a2814500080404822002920902184000800520406510402800800c24080420880c004061a0484080100482110800110420d204848200069101244304240820020001008800844005800300068020304000240008820008021100308121000a0100c100100109865004b01100101a2080014084022c04400894804000026110820012110400134006812422000004400810420c001200801840009844204200140120a4034c12184902100110012800c30024480410182000ca0100020910000904014414010000182424c108800000264a00a00040000020000021828025000008808804124240800268808100a40000a21908305041248b00100020000344028924101840a4c10010002800084090000802800010080000d201220a04000941108204a4084112d00c800040208821000204040861020204845008901048021820000a4002022500080830000402584000c04082000820010084182802400014c00900402ca00040129900308860000020100000004308940024000220800a4884130120010c100141020041804069000001000004b4102100082120402000000006100c30012c02186034c04080010124580084000400400000012080920824480406102010c020100900801005a0504004082400c244008108040108004108001000121240140a0804030400020820102800000190420802c100840140241121028a0510000816c104a41840820044021244004820845004200048360100304004304000801100200900028100321000a08201824001001048028068200001804a21064020000844220000221021008100800104a2500000010002024024000900c224841200140101004a00108920900204000800801149128000900061040105004008268809001861100108941004040300808800020061a0014804122802404090110010024080002810400180000480100010d04004012890d10006000022196920000110004080410102094084094020100500082084c00c20504810006102104014032100c005024000208041221000a0814000032c204904068000004800a0024890400182124002900410c005808201020008004100a0004c308260008340945021040a00001821024041240a0010812180010000882400980404810080030082084420900d020004040a0104c02806004024084000022000012002820c800800001125308020048009100229000248168000309204a04800001100a40108b6004120402000000090400006080814084102020490400090c108800148241040025000340129008104805a0480004502000404822006c008225000028040125200b08248000100841000809020028800208040001201000204000068008000240208044009044a0c100021021020048b00000225860900060940224840a00800808100020b40140844001204004829108001264840108004020040a0000104c021224000040101220805208321040224001a4024810120884084490000100420004c16102c20522100030000c00080080894002c02c200008a20940001a04104041109200004a44048801101001008a00004005a0030884006000422504c100024008020308160861201265900040000001060000301000304a0000404100d02802100810892400402000000114430080024482812812900004c200061109004808b40009120200008000000120a01840221105020841200008004008201100140008200a0004490906010104094026000900c00084084010520084420034090800820124406092800d04090c101161000a0000816084800820100c20800000024030032080800506480802004d021a00108208100108a44940040104120020200048800221020248109040108804248a2110410000004422082900020000000004520020420802906102484020080012002080010820804420d80004004082020120004c801109101224904300008005000040b20145220065a0802116012020120000082000400124c20100000900434084806410880580420102c100800000001840204020048300008004860208248860200a00344000929000801140a4812020ca00240940140101864044008161020a24340021004009001848a68800224200104001000328000a04a2002002104000490914122002104c92002400d00184400010c00802024c800001001004908848040301a01800128900024801840809001100001008141040209820108020864005004048009101028804a0026084800c200148000048104000300000161220040040020125300000a0cb0890420c00004494104810c261200a08000020800808000800300220940800804105005900248021208044204240020001840900341821029220104100848101a04208900060001064004100804029001100308804320a6100030906030404084082890830180004004006102c821148040060008021a0000014102106000030080410c20010000000d02500420026190800404020000900c00882030000084000020020800800020d02400c020004008200804900000120264008920108004024008221021204a01900a09904200060100100001005804200809844105a20244b0000010126490020004900c00580832010802186420404880102884414402810c104800940009044021005200049008008a2120012114400020400826106910502400834890400500000016100002824534002980120104190400980102500010c04802410006180880802810084084086006000c040100208148105205a00001808204a00300a0000020c000800801040001024008049120001a41000a00021028040204100809300004800028144200000200268049000804b00a0800110002184c30012400182004002104030c80404c121069100260008341048105205940a0000402424490820190012000190086900d00182030430084120102424402000c00d000a0422810810184010004000802802410084810022180010404804820424000402000000004100080186400800420c000808304244040220044008004b04101008009025048140808300004800029061020804804008021300821100b0100400400104490100420ca41800308105100004244120024208220800b4000c101220a0c228041008004104a2000522100000c00000000c20000416012810002180c90004500002090024080c009245000040000024a25004009020008840144009109121020a4484110400c20100000192c208004048821121028020200b40804305200800140840100a41100000021124001144820028229000340040921009824144100008209061040021160108200300800004104024008860100020021b0002000820c005a04808000205000900209101224205100149844000a41004009120120020048300049021000900040148321a40800240828128a04844208004020860100908044020a00048940940300020248900049101804004061025109200808808100220045208100020108005100a09920020021300300805008801008140868100021a0810000900106480482000002004110092090100500020c101800008044a00221009301001008000120220004144848020205000008808040120a0024484002020100004822890c00000110032082010080024080112c20500000090100022080134484810400006104c00006410004404814084000d22094802890d100224804020840000a45b0080880c000060200840861020a2534002900400000080810004112900024c00080d101020840208048104a00000201008020a44000801024200040a4010014120802000400196c001204000121060109844a08000849124000048a0804820580480000814022004410004000812802194000182002100000804100000c84100402800810024024084002d008241000020108004801a0c240021224040104220820309801108840060005005008120808205a64000008044020864900220044201045000100904025244100049008004000b44000101321000a08109060000021200820904300a0184400000c00026024406002100424110024884c000a2000c228148224801104821101025001a4024010120802400c000808000005844920044100000000800840208024000128809304200308001940008800800a6110c30400020020182020880530082902800086400002802102006420480102800504010000884502000480824890110404180004002802c04010414804400582020c10904830c260208a0010400022030004100812420484080094000000420810900812804004006990010182110030000120082000c140900209a25200301025021a0000c900040321060100a20149004840a04001061008804800000128109821940000901009020000940104008040a04001028120000208121860200020000908105204844a0810882010000120420810022c841000840044021a0110400100c10100004800804112880000806002510420014884090030022410000086010c20000022180802900124010016020100020c00902820d824a0c32804502004480480100530402480022800c00106080000110900c04000404882822c820108a0114100002010806802000406000002112010820000434106100000004822884010086010022800000000010006800c30104114094002422c22500894002410906104030104400104420084082d200004840a20040200821308029101008000b04008021120840000948001025801100808860101204a0022106002006400c26000802004480020080910020500824110820c200a0406000c00d000808109925020200148000164101801848001001000000244a4080410000110082804002400530c20804112424180022090900900094c208000000800008140120105a2000000114400926000430080122d06100890810012400010810184900c000a00260804000060304b0814502000000814802010882424480002002080434080186102000180030004d020801900140828300005040849120224801a40241141224220248020148004860040b00008109004b4004104032504010002000130020580c209800108245304008120004821800801021000021000128068208804240900100008a04900b4000812006080000880d32500100802002132424410002110030102010c24012400c200208028840305801000000068020020308861809300020100b2090520084420410804130800404084190800986084434012420480014406910020126400410010c020200b0806006800920100024004120504020c10084022824090022000c008001204009900205a2020002090c000044040100041008000100a40020209225100a08048101840804148008204a4004080900130002114810012420882520084006430402020830002112100080c020069001044140060001125020900108048008040344008801120040200a0990000400104090804c108200244320100108044248041004004024040b2010c300a01a04060009008040004a0880120d000304809804025000304100068205840848a21109008840104000028120224000248101000024104020048024841800849004204021a00008841000824248120844000a20004020149120060008101804208205800a00044020a21008249008020005b00200008001840048040805201200004001900001a4484820000810882084406004110100580810894c12424020024102000400500002900d128000040100805001a04000840000001065204200029001a0014002086020c00400830010100002190c04892910004000404012402084104000880100080004892014810c80020830002510882080802180520420000886014022100590002086110ca05044a4102000082100c301004028004240020900008a4024490110c10806014002102400924010080004900002100416006800ca04040241804304001340a0086122120004c049000005005200b2900402082414010104810424084812880802080000c140000108a41800a0102422084004804102000922110490100c00022104c020021000844a00300848105201900a4014d20120010000182110000430402082000104000010880102402520480104400d000200228000028040944100825328200048140044301200b04060041028801200029800104860240a0012400c82410000890800424480c000160100a00208120009021220000240908005204800100820224004a4004092812906010080090020802114890012820c001840000040009a2420c80000112806110006000110182480c060001300040b0004082522884030884804502d02410894884800504084090814102002400824006102120400030000110182480022104000824004082980500084184094994420800400810086c101a0120c008160108040348101004305044008020804104021204308840000a0034400812120c000804100104200220344000800105a40000000128100800240101800329064800068049020224808121100100005940248900009060a0400080000500420806100410000424c12014110180004082080c008024100028801020a2000c10980802c844100041028105000144908140209004004029160100804800b2010100000034c201065108240848a28040000245a0822004000c041200829020301020a0090914000800504810014800082180020100010826480426000410c000040b20848201a4080800182120084010080082510c001948040004224000148940020300844200020048101840008a01008300245040008000001020304128028100001000249001329860004200120225001244108808308021a0490002800826410082180820020090020894122024020002890100c04480004100002100124414082000080030c00816400102584432004512802030020102400100594080004c10520100000990112004104082112c308860200800905005824000009060004004244b0004402880020c001840125241048060941000a6090802810100c04430404092000982000004810400402400802110000522124030800402022484c821849124001948a00044100204900048008028004200821005304841900308040024024200801800205800004009048021000000320828000040148a40908220004108061008000a40040269105021040040000845024a00008101168208004008828021008200948a6100002804590030800800004420c100109204a04a04221825004800008208061000804104808828201021008a0804402086094080004420d244000840041020a60008000861000004800a0090d309020140a4094002100010010900c101005048208160000000a0cb0004d20400180804090c201224300108020000040144a40104220800800840145020a0004016882400424404820110c001a00840a60801109220940340004020a0100420084112080100080910022402100810900022502110002806410922000410110c00804400086000030c02014004804d104805200001960020200b00200928200821b00048060204020104061964205000a0c12104012020420000006002000090810800400584180832092022024480404980402002184c849140220a2000400004430482020000102c00806494010002d10c221048828149200020a04301140304840900a08021124820008800100000a04148820040208024240008108109040a4000100920c20190012010c221001300021040308a0504086082102006184834012120080124c040108100000804300040028000108360020025200008a40800300261a0410892000000480002812d201040208201820004a2004402914400106020482004810000400894004830820510080000100502580026004032020080004100522500000c34080100482134002190030422424802904c009820200300001220061048b00000024a04004061100308200104221808121800a00048844000804340900144109005a0880102010122024c000024208201900900800001020004360020220840a4082002420884100004094102800010c10880420126100000902010026020006000c22d06504882810d32484480004080900480434402112002102000c20004400800030092984c008021040821008021804a4020082500006414004800400104120020812010c04514480010030886130014190120120000004892020002080012000810882014420004502d000940800100125200308041048124204104a20000024021040b0184022c00020010800c00080084030010510020404010000c22c04180000880000120500416996822480530082182d20402080820994400402020800882020c04000002800902004030496080800024010020004002400030432800930804594084880402102110890806400082004014094000900400c908164008864808061001000224140820905000024104168020028a0100004002502404000c840061200a0000480984820000520c000041100a24b44201808100064800120140300800100029048124245a4084800c20c020148200000008020308021144205040000801000108000204a20809000200100900909221021b0c20814000084014000010c008061044a0802500c20010c061108004a20a40021109008204004021800308264108900108104004108029868124204b44800024029801108208060004001248000020205045040b0000d008044100300828000045808808109221a20100228060108040140868804200840a0090112102c20000814102400d024808009004128040200000060001205100000001004a2020400094022020114082000102806104c140104001020344101028004a6400080102c009a20900a4104d10426000800000d200040800061121204804a4402182920d040200348064020001304808000001824040928108101220208800041000001908048004221205000249000024045844a20020104000944249805228000044860860208004800900021000800048a00820209204048020840300a00304241808124a4434022080800502010c90810020982000010090c100200a0c109000029800800a41060029201800248104125861a08000908100200340061020100000200a0904122002400894914010080020812000c109a0004404082030000004810000920004020026886012000090080810030180014820104020500130000000400d204a00028120028a24200b0100420500184000880110406400026114102c84010420102c00c860208a4182102402114002094800d00084402006502804410084102022804410016810c124201004220809028244200049920000041a4084184400da01100820024108240040928120000004804821820100244000a4014010004500800086102c844204208001221820340840101208a0004004814810180100480004112002020c021000120240148200949101200900041960108240200828005228801a0010804000880114812806000400104032110800084400436084812800410094090402122180c348160104001900240001305801004801824004004300840820209224204228061100200b40300041200244800200008120040100109001300204900828800028861b04040061200001008008100300005800b21160020860000a4104800426580000800c02002010804002130c800840801100008040b44240900200a0400012802c00c221244320009000a40200001064005000840148845220820100100101320005104a0010c20806084410000100802420014106020c20124802114100002430c840021225240000020145024041104228020028a4030424110810002084800892500982420c100108200a45a0880002412900010c040028101001940a20145200200a0404800030004424084182c30100024080992400c02000c82906020104400420900010180014c200809101001840a2804502184580802002030020030020080c02000004400900402d001200969808000220800920001128200b0096184000822100826010912402480000112000c84090024002d10084110c20910102422430c10982800104184800002810826000824182d125204048100040225260204340108008a00240021100124001948a01040001200140869004205004008820100008840008960004101024000b40108205245800020049220005244000908029861900301800001021044120020204a4080080910c02120000402004900c020908300808000205a0820114000c000b4026090000100110880882102ca04204009020101a24008b29049028020244320020109061040a0890000000110c34012022c800b00049904204021208140924220001040840144004a05204000101029240a0c12100512500100810080902124420036994020024110000102d22000180c00002002102400c800028204020000309004100060140820001100001040040840004020b08141808204800944040100225000808a0180522880130c84006800d26024c021100021240a0080080102502414016000c20026000c041828020801140060104108821a00000045224004000828108108805040000060008224100260044204244100840844305840208168049128001140a21009205800244000061208800000060048100004a4c300104000804048820064028260940120040225000804068860200041300060109000020a4484190000820410486900410424100830902000900000c30002030120010812090520102500c000040008804304a0102912484090c10006000d22000080884c20886020092900010026480012002810002410882014102100400814100100c041000841805104820340100001004821248909848004060008200161021a60a00100001004045048a0800812404020020010832000084006092402c001b00200001201025108029840300224a0c90000400120410c200024008240148b0814822106100000012020c845a0006810930806020404880100800510410802c104a01844220000129a0484400000900804110006094820022430000090802c044240020805024801b08b4104002100524c100008101821204b01061001040b4c120064228000840108100301801804008020120241044008908209841808148164000a0004802080400c224800a0002c101240b04961001104000000368041001a4510420184120000410002012820d02084414084402902010c001124009a24008808008028800004300004108045840140808124a6000010112120000520080810930106004c10882000c200100008024004a40240201140021824a40301004008021108108809100805000240028108004140841028229821900209005200a0524c80914030c800808300009108a2024002086c12c00410802810500004410400904902080030480092002180084c201005205004040100920300800a4020100d008a0490880100c02022180084000812006520804800002c201200a2180000880034ca08005201000204040104005244800821068128024104320009205064908800800004800b0c108121120201044040829301041904040040028000144160000008045200928145020a4004022182030d22080004000830420490802906010080510026000d025000248148801000821344109848200064048028025008004108a00021024221800a0000820480090424190022400584482112012400024824010500022130802804820402024000004400004490002080c02c025040140941220a4520c200009004000a00248824109841a00940001008a04000941064000840000a0810500120084c06006c20000590020004c305004a08200928220244044209824124041804101004009a2400880810000500120c10800802980424426086002926584004800d10500100802912810800110420080820c86104c10190420c20530080010810100104400802900826080486004110024190032084800106400800914110080114480980d024060348200824208021348000804300820040308164100020b00300041204044000800100004020000361129008a00304a20005005000000b0890402580020c80884000124000c221100020200844b21808000064008128049101820a04200900204040800a21024325001a40000840200801008001804008225800021024001820808241008001220940a6800422020420420904902c844204200800200820904308821220825140048164308801004a0002010184080836006410506110080090512104020014086822800124086100410480020c241105020004204101120301045204220029100804200941829000044008000804000825100100068120a0094400010c02480190020102022ca0100410100030d260840128141108260248b01801008001840a48104205000a04048061008004200a6802412886100884016022400100810980420c80500012010c02020004404082c00124510830810000102120006090002804400004880c028800048900060205800204021028005024840100040101240000941808129044100908849300a2180412986100804490024812802806104c10912120582014000900020c02000402810900922000c00006c300021900900144200220108041108220040a00240921024840204240025025220000901008000a00a08b0010000102490c02000d308020108148801220a60904048040008840240240004004801240809121224a05200801928008a04a0c801001120060240a60001220044008820000101841100220001220a0090000110902d06180420000420102434014880810806184892904000002090414000112020404084010920400500832000910000190424802c32400014414080420480110000880800100104822012812022400ca20065200040940200141001a04b0030892110c84400000110802906184080884402920424486004c304820a00901165100000008000060224044808248805000804300248049000800140061821221821a0010114000080024c128940301a0100c200125120a04008140028024060100248840121a4400812894110820514000112020c001800848021000204044848060300040a0c22100c021824204a2082110502094000094802484130c160101020245800a48021201840908a0014020c80100086884c10d20424810110910800400820006810c00184022804022106490004180012420080406900d100801244b4892002000414812112c009861204200024100840804101800208044008b60100200021204349000220200844800905300041100a4084400c20014402014000822480800914000920080c90100d028260140b40040124065300129020228804844020001001040a08241004220021040061120008820a4032900510082400894080020c02410014094930580100c008028008004140229005009000a04201860009800144061060105045844028001028044a4810080c12806004014800810420490c120120008a01000a2910c104841000140100000a2130000110430022504080104d02120090080106120024100816004410122400c24086102420180400190022902084804890502082014880990410ca6480080106c100200a0090184102d001048160040000860a08001140304801204060121109040004148104020200208028020009a4000ca0810900006010092002902804510802810c000a4080010092032884484406810c009800040b09800204804208829068004260808101068009204240000861320020140a20141301801a0026002100c04400082990130402034480104102582120c04012000020120c30800d10826094806000000d041800a20140220064a00129908104005840820105001820108208804005220240021840209001004900005120a2404880104102402184830000d00586010034084810884120084912520002010830806402182004494884020404080400106912880480032100100500004004080410424400c328000304a00a0082980812902010c048840020a2104812980020804000c10806400984004420082c201244000a6010430024000422094800000480484112d000020a4810002120522010804086010504420092100000920420410100d10c205100a08100004860100329800024044000048028229020844048820228021044160104100860a0012910d00022020496082522000500010004c204800000041969100040b04220800328841808241065004a0530884010030020400000116d00900014802004430120584834000c00402090012102022c800000021900220840040809041008804040840028304024204209109120060000a4184400520480890884d12420130002004130400400422812d225001a4824084122022430010082c105261040220004121840200b4080c10d240808948808320005100121801108000904229025325020004a01920208204200060864004844000201049021a44304b0104c205000140128809201004104248009028205904a4102022882000434000000c201048900808308224a08200168000200148800000124004148040141121801a0824800800c805004a20101100040a44909864008821104048848008a20008a0800412084010ca0000422802104086880c025044000021961108840340240929108000b00a00101209004340820124209040208808061121a2404c060840321001940800004000065808000101200805940a0910400c820144908140009000204048800205a00a4800002110884480806080c00020004026000912102080c269061104a45200809008104021340301160005004200901844208020240108005108064240240028329060848108104101a60904201141224804244008828228841a0014096120100000484010c009224044821041100a0010812006102124004016890912080420830084820c801340020920300000048000001025805000969060200041840a09104021020a48021821200240100020944104a21304260028000040304200901024801b0020800402c221100848920300804a0c800049009860a0c10084402004190810890d02126400816000820c241a0000000500982004000900522080500892006030480584c201108008000944b4186512020510084884500020520810096830484180000800822886010c00092022180504484092830406404c008040029800344a2004000d204800048104320225300160029208200304861005329040b04b0000520500420c84080c00c021244b20060120844240000020221021800100900300841b0020802912020090084802c205801144000000005a20040149820004a25848a0014d009a2030002184820902400092004520080410c26184112004424000812910484124800010100d021044160060100a0020c00802402920400c24100822424110034094930082080406004800820094000192820502020400190402400020c801140208245800128004021004244821868020224808908040220841908248121320040040a0012d100020104049044008a2024014814020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

def smallPrimes : List Nat :=
  (List.range 252).filter (fun p => p%2 == 1 && A347259Cert.primeFlag p)

def primeInput := FullSieve.primeInput 22 oddPrimes
def semis := FullSieve.dilateUnion 22 oddPrimes smallPrimes
def allOdds : Nat := (1 <<< 4194304) - 1

end A347259.CappedTail

end

/- Source module Kronecker. -/
section

/-! Natural-number polynomial convolution by carry-free radix packing. -/
namespace A347259.Kronecker

open Polynomial Finset

theorem packed_range (radix n : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits radix ((List.range n).map f) = ∑ i ∈ range n, f i * radix^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, sum_range_succ]
    simp [Nat.mul_comm]

theorem digit_of_bounded_list {radix : ℕ} (hr : 0 < radix) (ds : List ℕ)
    (bounded : ∀ x ∈ ds, x < radix) (k : ℕ) (hk : k < ds.length) :
    Nat.ofDigits radix ds / radix^k % radix = ds[k] := by
  induction ds generalizing k with
  | nil => simp at hk
  | cons d ds ih =>
    cases k with
    | zero => simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt (bounded d (by simp))]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.ofDigits_div_eq_ofDigits_tail hr (d::ds) bounded]
      simpa using ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)) k (by simpa using hk)

/-- Every bounded coefficient of the evaluated polynomial is the corresponding radix digit. -/
theorem coeff_eq_digit (p : Polynomial ℕ) {radix : ℕ} (hr : 0 < radix)
    (bound : ∀ i, p.coeff i < radix) (k : ℕ) : p.eval radix / radix^k % radix = p.coeff k := by
  let n := max p.natDegree k + 1
  have hn : p.natDegree < n := by dsimp [n]; omega
  have hk : k < n := by dsimp [n]; omega
  rw [Polynomial.eval_eq_sum_range' hn, ← packed_range]
  have h : k < ((List.range n).map p.coeff).length := by simpa using hk
  rw [digit_of_bounded_list hr _ (by simpa using fun i (_ : i < n) => bound i) k h]
  simp

/-- Integer multiplication of packed inputs computes the exact convolution. -/
theorem convolution_digit (p q : Polynomial ℕ) {radix : ℕ} (hr : 0 < radix)
    (bound : ∀ i, (p*q).coeff i < radix) (k : ℕ) :
    p.eval radix * q.eval radix / radix^k % radix =
      ∑ i ∈ range (k+1), p.coeff i * q.coeff (k-i) := by
  rw [← Polynomial.eval_mul, coeff_eq_digit _ hr bound, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]


end A347259.Kronecker

end

/- Source module Indicator. -/
section

namespace A347259.Kronecker

open Polynomial Finset

noncomputable def supportPoly (S : Finset ℕ) : Polynomial ℕ := ∑ i ∈ S, monomial i 1

@[simp] theorem coeff_supportPoly (S : Finset ℕ) (i : ℕ) :
    (supportPoly S).coeff i = if i∈S then 1 else 0 := by
  classical
  simp [supportPoly, finsetSum_coeff, coeff_monomial]

@[simp] theorem eval_supportPoly (S : Finset ℕ) (b : ℕ) :
    (supportPoly S).eval b = ∑ i∈S, b^i := by
  classical
  simp [supportPoly, eval_finsetSum]

theorem support_product_coeff (S T : Finset ℕ) (k : ℕ) :
    (supportPoly S * supportPoly T).coeff k =
      ((range (k+1)).filter (fun i => i∈S ∧ k-i∈T)).card := by
  classical
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i hi
  simp only [coeff_supportPoly]
  split_ifs <;> simp_all

/-- `S.card` bounds every coefficient, regardless of the tail of the second input. -/
theorem support_product_bound (S T : Finset ℕ) (k : ℕ) :
    (supportPoly S * supportPoly T).coeff k ≤ S.card := by
  rw [support_product_coeff]
  exact card_le_card (fun i hi => (mem_filter.mp hi).2.1)

/-- The radix only has to exceed the count of set bits in the first factor. -/
theorem support_product_digit (S T : Finset ℕ) {b : ℕ} (hb : S.card < b) (k : ℕ) :
    (∑ i∈S, b^i)*(∑ i∈T, b^i) / b^k % b =
      ((range (k+1)).filter (fun i => i∈S ∧ k-i∈T)).card := by
  rw [← eval_supportPoly, ← eval_supportPoly, ← Polynomial.eval_mul,
    coeff_eq_digit _ (by omega : 0 < b) (fun i => (support_product_bound S T i).trans_lt hb),
    support_product_coeff]


end A347259.Kronecker

end

/- Source module Spread. -/
section

namespace A347259.Kronecker
open Finset

/-- Expand a bit mask to one bit per block of `w` positions. Each recursion reads
two disjoint halves, which keeps mask extraction logarithmic in the input length. -/
def spread (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x.testBit 0 then 1 else 0
  | d+1, x =>
    let h := 2^d
    spread w d (x % 2^h) + (spread w d (x >>> h) <<< (w*h))

theorem spread_sum (w d x : ℕ) :
    spread w d x = ∑ i ∈ range (2^d), if x.testBit i then (2^w)^i else 0 := by
  induction d generalizing x with
  | zero => simp [spread]
  | succ d ih =>
    rw [spread, ih, ih, pow_succ, Nat.mul_two, sum_range_add, Nat.shiftLeft_eq,
      pow_mul, Finset.sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · apply sum_congr rfl
      intro i hi
      rw [Nat.testBit_shiftRight, pow_add]
      split <;> simp_all [mul_comm]

def bitSupport (d x : ℕ) : Finset ℕ := (range (2^d)).filter (fun i => x.testBit i)

theorem spread_support (w d x : ℕ) : spread w d x = ∑ i∈bitSupport d x, (2^w)^i := by
  rw [spread_sum, bitSupport, sum_filter]

/-- A `2^d`-bit input has at most `2^d` set bits. `w>d` suffices for exact
coefficient extraction, including convolution coordinates beyond the input width. -/
theorem spread_product (w d x y k : ℕ) (width : d < w) :
    ((spread w d x * spread w d y) >>> (w*k)) % (2^w) =
      ((range (k+1)).filter (fun i => i∈bitSupport d x ∧ k-i∈bitSupport d y)).card := by
  have size : (bitSupport d x).card ≤ 2^d := by
    simpa [bitSupport] using card_le_card (filter_subset (fun i => x.testBit i = true) (range (2^d)))
  have rb : (bitSupport d x).card < 2^w := lt_of_le_of_lt size (Nat.pow_lt_pow_right (by decide) width)
  rw [Nat.shiftRight_eq_div_pow, pow_mul, spread_support, spread_support]
  exact support_product_digit _ _ rb _

end A347259.Kronecker

end

/- Source module PrimeProduct. -/
section

/-! A347259 as the convolution of the prime and odd-semiprime indicators. -/
namespace OMA.S_oeis_a347259

/-- For `q ≤ k`, the odd remainder in a representation of `2*k+1` is
`2*(k-q)+1`. Values of either input at indices `≥ N` are immaterial. -/
theorem odd_ways_eq_convolution {N k : ℕ} (hk : k < N) (pr semi : ℕ → ℕ)
    (hp : ∀ q < N, pr q = if q.Prime then 1 else 0)
    (hs : ∀ j < N, semi j = if ArithmeticFunction.cardFactors (2*j+1) = 2 then 1 else 0) :
    ways (2*k+1) = ∑ q ∈ Finset.range (k+1), pr q * semi (k-q) := by
  let good := fun q : ℕ => q.Prime ∧ ArithmeticFunction.cardFactors (2*(k-q)+1) = 2
  have hcard : ways (2*k+1) = ((Finset.range (k+1)).filter good).card := by
    unfold ways
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, good]
    by_cases hq : q ≤ k
    · have hrem : 2*k+1-2*q = 2*(k-q)+1 := by omega
      simp [hrem, show q < 2*k+1 by omega, show 2*q < 2*k+1 by omega,
        show q < k+1 by omega]
    · have h1 : ¬ 2*q < 2*k+1 := by omega
      have h2 : ¬ q < k+1 := by omega
      simp [h1,h2]
  rw [hcard]
  calc
    _ = ∑ q ∈ Finset.range (k+1), (if good q then 1 else 0 : ℕ) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' := Finset.mem_range.mp hq
      rw [hp q (by omega), hs (k-q) (by omega)]
      by_cases p : q.Prime <;> by_cases s : ArithmeticFunction.cardFactors (2*(k-q)+1) = 2 <;>
        simp [good,p,s]

/-- The `k`th product coefficient is exactly the registered count. -/
theorem odd_ways_eq_product_coeff {N k : ℕ} (hk : k < N) (pr semi : Polynomial ℕ)
    (hp : ∀ q < N, pr.coeff q = if q.Prime then 1 else 0)
    (hs : ∀ j < N, semi.coeff j = if ArithmeticFunction.cardFactors (2*j+1) = 2 then 1 else 0) :
    ways (2*k+1) = (pr * semi).coeff k := by
  rw [odd_ways_eq_convolution hk pr.coeff semi.coeff hp hs, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end OMA.S_oeis_a347259

end

/- Source module Exact. -/
section

namespace A347259.Kronecker
open Polynomial Finset OMA.S_oeis_a347259

/-- A single ordinary Nat multiplication handles all odd targets below `2*(2^d)`.
The two inputs are compact masks with one bit per prime or odd semiprime. -/
theorem ways_packed (w d pr semi : ℕ) (hw : d < w)
    (hp : ∀ i < 2^d, pr.testBit i = true ↔ i.Prime)
    (hs : ∀ i < 2^d, semi.testBit i = true ↔ ArithmeticFunction.cardFactors (2*i+1) = 2)
    (k : ℕ) (hk : k < 2^d) : ways (2*k+1) =
      ((spread w d pr * spread w d semi) >>> (w*k)) % (2^w) := by
  let P := supportPoly (bitSupport d pr)
  let S := supportPoly (bitSupport d semi)
  have h₁ (i : ℕ) (hi : i < 2^d) : P.coeff i = if i.Prime then 1 else 0 := by
    simp [P, bitSupport, hi, hp i hi]
  have h₂ (i : ℕ) (hi : i < 2^d) : S.coeff i =
      if ArithmeticFunction.cardFactors (2*i+1) = 2 then 1 else 0 := by
    simp [S, bitSupport, hi, hs i hi]
  rw [odd_ways_eq_product_coeff hk P S h₁ h₂, spread_product w d pr semi k hw]
  exact support_product_coeff _ _ _


end A347259.Kronecker

end

/- Source module LaneEquality. -/
section

namespace A347259.Lanes

/-- In base `B`, the low `n` digits are all 1. -/
def ones (B n : ℕ) : ℕ := (B^n-1)/(B-1)

def digit (B C k : ℕ) : ℕ := C / B^k % B

theorem ones_succ {B : ℕ} (hb : 2 ≤ B) (n : ℕ) : ones B (n+1) = 1 + B*ones B n := by
  unfold ones
  rw [← Nat.geomSum_eq hb (n+1), ← Nat.geomSum_eq hb n, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', Nat.add_comm]

theorem digit_succ (B C k : ℕ) : digit B C (k+1) = digit B (C/B) k := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

/-- A common offset adds to every protected digit without a carry from a lower digit. -/
theorem add_lanes {B : ℕ} (hb : 2 ≤ B) (n C s : ℕ)
    (room : ∀ k < n, digit B C k + s < B) (k : ℕ) (hk : k < n) :
    digit B (C + s * ones B n) k = digit B C k + s := by
  induction n generalizing C k with
  | zero => omega
  | succ n ih =>
    have hbpos : 0 < B := by omega
    have low : C % B + s < B := by simpa [digit] using room 0 (by omega)
    have split : C + s * ones B (n+1) = (C % B + s) + B*(C/B+s*ones B n) := by
      rw [ones_succ hb]
      calc C + s*(1+B*ones B n) = (C%B+B*(C/B)) + s*(1+B*ones B n) := by rw [Nat.mod_add_div]
           _ = _ := by ring
    cases k with
    | zero => simp [digit, split, Nat.mod_eq_of_lt low]
    | succ k =>
      rw [digit_succ, digit_succ, split, Nat.add_mul_div_left _ _ hbpos,
        Nat.div_eq_of_lt low, Nat.zero_add]
      exact ih (C/B) (fun i hi => by simpa [←digit_succ] using room (i+1) (by omega)) k (by omega)

theorem high_bit (w C k : ℕ) :
    C.testBit ((w+1)*k+w) = (digit (2^(w+1)) C k).testBit w := by
  rw [digit, ←pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

theorem high_bit_iff {w x : ℕ} (hx : x < 2^w*2) : x.testBit w = decide (2^w ≤ x) := by
  by_cases h : 2^w ≤ x
  · have lower : x - 2^w < 2^w := by omega
    have split : x = 2^w*1 + (x-2^w) := by omega
    conv_lhs => rw [split, Nat.testBit_two_pow_mul_add 1 lower]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (by omega : x < 2^w)]
    simp [h]

/-- The spare high bit records whether a digit is at least `t`. -/
theorem threshold_bit (w n C t : ℕ) (ht : t ≤ 2^w)
    (bounded : ∀ k < n, digit (2^(w+1)) C k < 2^w) (k : ℕ) (hk : k < n) :
    (C + (2^w-t)*ones (2^(w+1)) n).testBit ((w+1)*k+w) =
      decide (t ≤ digit (2^(w+1)) C k) := by
  have hb : 2 ≤ 2^(w+1) := Nat.one_lt_two_pow (by omega)
  have room (i : ℕ) (hi : i < n) : digit (2^(w+1)) C i + (2^w-t) < 2^(w+1) := by
    have := bounded i hi
    have eq : 2^(w+1) = 2^w*2 := pow_succ _ _
    omega
  rw [high_bit, add_lanes hb n C _ room k hk,
    high_bit_iff (by simpa only [←pow_succ] using room k hk)]
  have hx := bounded k hk
  by_cases h : t ≤ digit (2^(w+1)) C k
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

/-- Adjacent threshold masks differ in a high bit exactly at a target digit. -/
def equalLanes (w n C t : ℕ) :=
  let H := 2^w
  let L := ones (2^(w+1)) n
  ((C + (H-t)*L) ^^^ (C + (H-(t+1))*L)) &&& (H*L)

theorem equalLanes_bit (w n C t : ℕ) (ht : t < 2^w)
    (bounded : ∀ k < n, digit (2^(w+1)) C k < 2^w) (k : ℕ) (hk : k < n) :
    (equalLanes w n C t).testBit ((w+1)*k+w) = decide (digit (2^(w+1)) C k = t) := by
  have g := threshold_bit w n 0 0 (by omega) (by simp [digit]) k hk
  simp [digit] at g
  rw [equalLanes, Nat.testBit_and, Nat.testBit_xor, threshold_bit w n C t ht.le bounded k hk,
    threshold_bit w n C (t+1) (by omega) bounded k hk, g, Bool.and_true]
  by_cases h : digit (2^(w+1)) C k=t
  · simp [h]
  · by_cases small : digit (2^(w+1)) C k<t
    · simp [h, show ¬(t ≤ digit (2^(w+1)) C k) by omega,
        show ¬(t+1 ≤ digit (2^(w+1)) C k) by omega]
    · simp [h, show t ≤ digit (2^(w+1)) C k by omega,
        show t+1 ≤ digit (2^(w+1)) C k by omega]

theorem excluded_of_zero (w n C t mask : ℕ) (ht : t < 2^w)
    (bounded : ∀ k < n, digit (2^(w+1)) C k < 2^w)
    (zero : mask &&& equalLanes w n C t = 0) (k : ℕ) (hk : k < n)
    (selected : mask.testBit ((w+1)*k+w) = true) : digit (2^(w+1)) C k ≠ t := by
  have h := congrArg (fun x : ℕ => x.testBit ((w+1)*k+w)) zero
  simpa [Nat.testBit_and,selected,equalLanes_bit _ _ _ _ ht bounded k hk] using h


end A347259.Lanes

end

/- Source module WholeRange. -/
section

namespace A347259.Kronecker
open Finset Polynomial OMA.S_oeis_a347259

theorem spread_lane (w d x k : ℕ) (hw : 0 < w) (hk : k < 2^d) :
    (spread w d x).testBit (w*k) = x.testBit k := by
  have hb : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  have bounded (i : ℕ) : (supportPoly (bitSupport d x)).coeff i < 2^w := by
    rw [coeff_supportPoly]; split <;> omega
  have digit := coeff_eq_digit _ (by omega : 0 < 2^w) bounded k
  rw [eval_supportPoly, ←spread_support, ←pow_mul, coeff_supportPoly] at digit
  have bit := congrArg (fun z : ℕ => z.testBit 0) digit
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.zero_add, decide_eq_true hw, Bool.true_and] at bit
  cases hx : x.testBit k <;> simpa [bitSupport, hk, hx] using bit

def excludedMask (w d pr semi sel t : ℕ) : ℕ :=
  ((spread (w+1) d sel) <<< w) &&&
    Lanes.equalLanes w (2^d) (spread (w+1) d pr * spread (w+1) d semi) t

/-- The zero word excludes a target count at *every* prime in the given odd range. -/
theorem ways_excluded_of_zero_mask (w d pr semi sel t : ℕ) (hw : d < w) (ht : t < 2^w)
    (hp : ∀ i < 2^d, pr.testBit i = true ↔ i.Prime)
    (hs : ∀ i < 2^d, semi.testBit i = true ↔ ArithmeticFunction.cardFactors (2*i+1) = 2)
    (htarget : ∀ k < 2^d, (2*k+1).Prime → sel.testBit k = true)
    (zero : excludedMask w d pr semi sel t = 0) :
    ∀ k < 2^d, (2*k+1).Prime → ways (2*k+1) ≠ t := by
  let C := spread (w+1) d pr * spread (w+1) d semi
  have H (k : ℕ) (hk : k < 2^d) : ways (2*k+1) = Lanes.digit (2^(w+1)) C k := by
    simpa [C, Lanes.digit,Nat.shiftRight_eq_div_pow,pow_mul] using
      ways_packed (w+1) d pr semi (by omega) hp hs k hk
  have bound (k : ℕ) (hk : k < 2^d) : Lanes.digit (2^(w+1)) C k < 2^w := by
    change C / (2^(w+1))^k % 2^(w+1) < 2^w
    dsimp only [C]
    rw [←pow_mul, ←Nat.shiftRight_eq_div_pow,
      spread_product (w+1) d pr semi k (by omega)]
    have count := card_filter_le (range (k+1)) (fun i => i∈bitSupport d pr ∧ k-i∈bitSupport d semi)
    simp only [card_range] at count
    have := Nat.pow_lt_pow_right (a:=2) (by decide) hw
    omega
  intro k hk prime
  rw [H k hk]
  apply Lanes.excluded_of_zero w _ C t _ ht bound zero k hk
  rw [Nat.testBit_shiftLeft, show (w+1)*k+w-w = (w+1)*k by omega,
    spread_lane _ _ _ _ (by omega) hk, htarget k hk prime]
  simp


theorem ways_prime_range (w d pr semi sel : ℕ) (hw : d < w) (large : 2701 < 2^w)
    (hp : ∀ i < 2^d, pr.testBit i = true ↔ i.Prime)
    (hs : ∀ i < 2^d, semi.testBit i = true ↔ ArithmeticFunction.cardFactors (2*i+1) = 2)
    (htarget : ∀ k < 2^d, (2*k+1).Prime → sel.testBit k = true)
    (z₁ : excludedMask w d pr semi sel 41 = 0) (z₂ : excludedMask w d pr semi sel 666 = 0)
    (z₃ : excludedMask w d pr semi sel 1277 = 0) (z₄ : excludedMask w d pr semi sel 2701 = 0) :
    ∀ P : ℕ, P.Prime → P < 2*(2^d) →
      ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
  intro P prime bound
  rcases prime.eq_two_or_odd with rfl | ho
  · decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr ho
    have hk : k < 2^d := by omega
    have step (t : ℕ) (small : t < 2^w) (z : excludedMask w d pr semi sel t=0) :=
      ways_excluded_of_zero_mask w d pr semi sel t hw small hp hs htarget z k hk prime
    exact ⟨step 41 (by omega) z₁, step 666 (by omega) z₂, step 1277 (by omega) z₃,
      step 2701 large z₄⟩


end A347259.Kronecker

end

/- Source module Reconstruct. -/
section

namespace A347259.Stretch

/-- A full bit specification identifies the radix evaluation, including all
bits above the final lane. -/
theorem sumRepresented {w N z x : ℕ} (hw : 0 < w)
    (spec : ∀ i j, j < w → z.testBit (w*i+j) = (decide (i<N ∧ j<1) && x.testBit i)) :
    z = ∑ i ∈ Finset.range N, if x.testBit i then (2^w)^i else 0 := by
  let f := fun i => if x.testBit i then 1 else 0
  let ds := (List.range N).map f
  have hb : 1 < (2:ℕ)^w := Nat.one_lt_two_pow (by omega)
  have bd : ∀ y∈ds, y<(2:ℕ)^w := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    dsimp [f]; split <;> omega
  have len : ds.length=N := by simp [ds]
  have pe : Nat.ofDigits (2^w) ds = ∑ i ∈ Finset.range N, if x.testBit i then (2^w)^i else 0 := by
    rw [A347259.Kronecker.packed_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]; split <;> simp
  rw [← pe]
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/w
  let j := k%w
  have hj : j<w := Nat.mod_lt _ hw
  have hk : w*i+j=k := Nat.div_add_mod k w
  rw [← hk, spec i j hj]
  let y := Nat.ofDigits (2^w) ds
  have bit : y.testBit (w*i+j) = (y / (2^w)^i % 2^w).testBit j := by
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hj, Nat.add_comm]
  change _ = y.testBit (w*i+j)
  rw [bit]
  by_cases hi : i < N
  · have hlen : i<ds.length := len ▸ hi
    have dig := A347259.Kronecker.digit_of_bounded_list (by omega : 0 < 2^w) ds bd i hlen
    change y / (2^w)^i % 2^w = ds[i] at dig
    rw [dig]
    have val : ds[i] = f i := by simp [ds]
    rw [val]
    by_cases hx : x.testBit i = true
    · rw [show f i = 2^0 by simp [f,hx], Nat.testBit_two_pow]
      by_cases hz : j=0 <;> simp [hi, hx, hz, eq_comm]
    · simp [f,hx]
  · have hen : ds.length ≤ i := by omega
    have div0 : y / (2^w)^i = 0 := by
      rw [show y=Nat.ofDigits (2^w) ds from rfl,
        Nat.ofDigits_div_pow_eq_ofDigits_drop i (by omega) ds bd, List.drop_eq_nil_of_le hen]
      rfl
    simp [div0,hi]

end A347259.Stretch

end

/- Source module FastBridge. -/
section

namespace A347259.Stretch

/-- The register-wide logarithmic-stage implementation is equal to the
reference divide-and-conquer expansion on every compact mask. -/
theorem fast_eq_spread {w : ℕ} (hw : 0<w) (d x : ℕ) :
    fast w d x = A347259.Kronecker.spread w d x := by
  rw [A347259.Kronecker.spread_sum]
  apply sumRepresented hw
  intro i j hj
  have h := fast_bits hw d x i j hj
  by_cases zj : j=0
  · simpa [zj] using h
  · have hneg : ¬j<1 := by omega
    simpa [hneg] using h

end A347259.Stretch

end

/- Source module SubsetWays. -/
section

namespace A347259.Subset
open OMA.S_oeis_a347259 A347259.Kronecker

/-- Any chosen prime times a prime is a semiprime; multiple possible
factorizations of the same number contribute a single flag. -/
theorem semiprime_of_product {m p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hm : m=p*r) :
    ArithmeticFunction.cardFactors m=2 := by
  rw [hm, ArithmeticFunction.cardFactors_mul hp.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hr]

/-- A partial prime mask and a partial odd-semiprime mask give a lower bound
on the registered count at every coefficient. No completeness is needed. -/
theorem subset_product_le_ways {N k : ℕ} (hk : k < N) (S T : Finset ℕ)
    (hp : ∀ q < N, q ∈ S → q.Prime)
    (hs : ∀ j < N, j ∈ T → ArithmeticFunction.cardFactors (2*j+1)=2) :
    (supportPoly S * supportPoly T).coeff k ≤ ways (2*k+1) := by
  let pr := fun q : ℕ => if q.Prime then 1 else 0
  let semi := fun j : ℕ => if ArithmeticFunction.cardFactors (2*j+1)=2 then 1 else 0
  rw [odd_ways_eq_convolution hk pr semi (fun _ _ => rfl) (fun _ _ => rfl),
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_le_sum
  intro q hq
  have hq' := Finset.mem_range.mp hq
  simp only [coeff_supportPoly]
  by_cases ha : q ∈ S
  · have hqprim := hp q (by omega) ha
    by_cases hb : k-q ∈ T
    · have hsemi := hs _ (by omega) hb
      simp [pr,semi,ha,hb,hqprim,hsemi]
    · simp [ha,hb]
  · simp [ha]

theorem chosen_product_le_ways {N k : ℕ} (hk : k < N) (S T small : Finset ℕ)
    (hq : ∀ q < N, q ∈ S → q.Prime)
    (hsmall : ∀ p ∈ small, p.Prime)
    (hs : ∀ j < N, j ∈ T → ∃ p ∈ small, ∃ r : ℕ, r.Prime ∧ 2*j+1=p*r) :
    (supportPoly S * supportPoly T).coeff k ≤ ways (2*k+1) :=
  subset_product_le_ways hk S T hq (by
    intro j hj h
    obtain ⟨p,hp,r,hr,eq⟩ := hs j hj h
    exact semiprime_of_product (hsmall _ hp) hr eq)

end A347259.Subset

end

/- Source module LaneWords. -/
section

namespace A347259.Lanes

/-- Build a long geometric word with bounded-size shift operands. -/
def shiftOnes (w n : ℕ) : ℕ :=
  ((1 <<< ((w+1)*n))-1) / ((1 <<< (w+1))-1)

theorem shiftOnes_eq (w n : ℕ) : shiftOnes w n = ones (2^(w+1)) n := by
  simp [shiftOnes, ones, Nat.shiftLeft_eq, pow_mul]

def equalWord (w n C t : ℕ) : ℕ :=
  let H := 2^w
  let L := shiftOnes w n
  ((C + (H-t)*L) ^^^ (C + (H-(t+1))*L)) &&& (H*L)

theorem equalWord_eq (w n C t : ℕ) : equalWord w n C t = equalLanes w n C t := by
  simp [equalWord, equalLanes, shiftOnes_eq]

end A347259.Lanes

end

/- Source module Tail. -/
section

namespace A347259.Kronecker
open Finset OMA.S_oeis_a347259

/-- Nonzero bits flag indices at or above lo whose subset count is below t. -/
def tailMisses (w d lo pr semi sel t : ℕ) : ℕ :=
  let n := 2^d
  let lanes := Lanes.shiftOnes w n
  let guard := Stretch.fast (w+1) d sel <<< w
  let prod := Stretch.fast (w+1) d pr * Stretch.fast (w+1) d semi
  let high := prod + (2^w-t)*lanes
  (guard ^^^ (guard &&& high)) >>> ((w+1)*lo)

theorem ways_ge_of_tailMisses (w d lo pr semi sel t : ℕ) (hw : d < w) (ht : t ≤ 2^w)
    (hp : ∀ i < 2^d, pr.testBit i = true → i.Prime)
    (hs : ∀ i < 2^d, semi.testBit i = true → ArithmeticFunction.cardFactors (2*i+1) = 2)
    (zero : tailMisses w d lo pr semi sel t = 0) (k : ℕ) (hl : lo ≤ k) (hk : k < 2^d)
    (selected : sel.testBit k = true) :
    t ≤ ways (2*k+1) := by
  let n := 2^d
  let B := 2^(w+1)
  let lanes := Lanes.ones B n
  let C := spread (w+1) d pr * spread (w+1) d semi
  let S := bitSupport d pr
  let T := bitSupport d semi
  have digit (i : ℕ) : Lanes.digit B C i =
      ((range (i+1)).filter (fun j => j ∈ S ∧ i-j ∈ T)).card := by
    simpa [Lanes.digit, B, C, S, T, Nat.shiftRight_eq_div_pow, pow_mul] using
      spread_product (w+1) d pr semi i (by omega)
  have bounded (i : ℕ) (hi : i < n) : Lanes.digit B C i < 2^w := by
    rw [digit]
    have count := card_filter_le (range (i+1)) (fun j => j∈S ∧ i-j∈T)
    simp only [card_range] at count
    have grow := Nat.pow_lt_pow_right (a:=2) (by decide) hw
    dsimp [n] at hi
    omega
  have lower := A347259.Subset.subset_product_le_ways hk S T
    (fun q hq hs => hp q hq (mem_filter.mp hs).2)
    (fun j hj h => hs j hj (mem_filter.mp h).2)
  rw [support_product_coeff, ←digit] at lower
  apply le_trans _ lower
  let selector := spread (w+1) d sel <<< w
  have guard : selector.testBit ((w+1)*k+w) = true := by
    rw [show selector = spread (w+1) d sel <<< w from rfl, Nat.testBit_shiftLeft,
      show (w+1)*k+w-w = (w+1)*k by omega, spread_lane _ _ _ _ (by omega) hk, selected]
    simp
  simp only [tailMisses, Stretch.fast_eq_spread (w := w+1) (by omega), Lanes.shiftOnes_eq] at zero
  change (selector ^^^ (selector &&& (C + (2^w-t)*lanes))) >>> ((w+1)*lo) = 0 at zero
  have flag := congrArg (fun x : ℕ => x.testBit ((w+1)*(k-lo)+w)) zero
  have idx : (w+1)*lo + ((w+1)*(k-lo)+w) = (w+1)*k+w := by
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hl]
  simp only [Nat.testBit_shiftRight, idx, Nat.testBit_xor, Nat.testBit_and, guard,
    Bool.true_and, Nat.zero_testBit] at flag
  have found := Lanes.threshold_bit w n C t ht bounded k hk
  change (C + (2^w-t)*lanes).testBit ((w+1)*k+w) = decide (t ≤ Lanes.digit B C k) at found
  by_contra! small
  rw [found, decide_eq_false (by omega)] at flag
  contradiction

end A347259.Kronecker

end

/- Source module TailLeaf. -/
section

namespace A347259.CappedTail

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tail_zero : Kronecker.tailMisses 23 22 131072 primeInput semis allOdds 2702 = 0 := by decide +kernel

end A347259.CappedTail

end

/- Source module CappedSemantics. -/
section

namespace A347259.CappedTail


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem oddSieve :
    oddPrimes = FullSieve.primeFromComposite 18 (FullSieve.fastOddComposites 262144) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem oddBound : oddPrimes < 2^262144 := by decide +kernel

/-- Every set bit of the capped word names a prime, even when queried beyond its support. -/
theorem odd_prime {i : ℕ} (hit : oddPrimes.testBit i = true) : (2*i+1).Prime := by
  by_cases small : i < 262144
  · have comp : FullSieve.OddCompositeWord 18 (FullSieve.fastOddComposites 262144) :=
      fun _ hi => FullSieve.fastOddComposites_bit hi (by decide)
    rw [oddSieve] at hit
    exact (FullSieve.primeFromComposite_correct comp small).mp hit
  · have bound := oddBound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small))
    rw [Nat.testBit_lt_two_pow bound] at hit
    contradiction

private theorem small_factor {p : ℕ} (h : p ∈ smallPrimes) : p.Prime ∧ p%2=1 := by
  simp only [smallPrimes,List.mem_filter,List.mem_range,Bool.and_eq_true,
    beq_iff_eq,A347259Cert.primeFlag_iff] at h
  exact ⟨h.2.2,h.2.1⟩

theorem prime_bit (j : ℕ) (hj : j < 2^22) (hit : primeInput.testBit j = true) : j.Prime := by
  rw [primeInput,FullSieve.primeInput,Nat.testBit_or,Bool.or_eq_true,
    FullSieve.oddDilate_bit (by decide) hj,show (4:ℕ) = 2^2 by decide,
    Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with ⟨i,rfl,bit⟩ | eq
  · exact odd_prime bit
  · have : j=2 := by omega
    simpa [this] using Nat.prime_two

theorem semi_bit (j : ℕ) (hj : j < 2^22) (hit : semis.testBit j = true) :
    ArithmeticFunction.cardFactors (2*j+1)=2 := by
  rw [semis,FullSieve.dilateUnion_bit _ _ _ hj _ (fun p hp => (small_factor hp).1.pos)] at hit
  obtain ⟨p,mem,i,ji,bit⟩ := hit
  obtain ⟨prime,parity⟩ := small_factor mem
  have split : 2*(p/2)+1=p := by omega
  have product : 2*j+1 = p*(2*i+1) := calc
    2*j+1 = p*(2*i)+(2*(p/2)+1) := by rw [ji]; ring
    _ = p*(2*i+1) := by rw [split]; ring
  have prime' := odd_prime bit
  rw [product,ArithmeticFunction.cardFactors_mul prime.ne_zero prime'.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime prime, ArithmeticFunction.cardFactors_apply_prime prime']

theorem all_bit (j : ℕ) (hj : j < 2^22) : allOdds.testBit j = true := by
  rw [allOdds,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hj


end A347259.CappedTail

end

/- Source module FullBoundary. -/
section

namespace A347259.Kronecker
open OMA.S_oeis_a347259

/-- The four exceptions are checked with one product, one selector, and one zero word. -/
def fourGuards (w d pr semi sel : ℕ) : ℕ :=
  let n := 2^d
  let prod := Stretch.fast (w+1) d pr * Stretch.fast (w+1) d semi
  let mask := Stretch.fast (w+1) d sel <<< w
  let test := fun t => mask &&& Lanes.equalWord w n prod t
  test 41 + test 666 + test 1277 + test 2701

theorem ways_prime_range_of_fourGuards (w d pr semi sel : ℕ)
    (hw : d < w) (large : 2701 < 2^w)
    (hp : ∀ i < 2^d, pr.testBit i = true ↔ i.Prime)
    (hs : ∀ i < 2^d, semi.testBit i = true ↔ ArithmeticFunction.cardFactors (2*i+1) = 2)
    (ht : ∀ k < 2^d, (2*k+1).Prime → sel.testBit k = true)
    (zero : fourGuards w d pr semi sel = 0) :
    ∀ P : ℕ, P.Prime → P < 2*2^d →
      ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
  rw [fourGuards] at zero
  simp only [Stretch.fast_eq_spread (w := w+1) (by omega), Lanes.equalWord_eq, Nat.add_eq_zero_iff] at zero
  exact ways_prime_range w d pr semi sel hw large hp hs ht
    zero.1.1.1 zero.1.1.2 zero.1.2 zero.2

/-- The remaining closed word equality uses only three specified sieve functions. -/
theorem full_range_of_computation
    (zero : fourGuards 23 22 (FullSieve.calcPrimeBits 4194304)
      (FullSieve.calcForwardSemi 22) (FullSieve.calcOddPrimeBits 22) = 0) :
    ∀ P : ℕ, P.Prime → P ≤ 8388607 →
      ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
  intro P prime bound
  exact ways_prime_range_of_fourGuards 23 22 _ _ _ (by decide) (by decide)
    (fun j hj => (FullSieve.full_input_masks j hj).1)
    (fun j hj => (FullSieve.full_input_masks j hj).2.1)
    (fun j hj h => (FullSieve.full_input_masks j hj).2.2.mpr h)
    zero P prime (show P < 8388608 by omega)

end A347259.Kronecker

end

/- Source module CompactHead. -/
section

namespace A347259.CappedTail
open OMA.S_oeis_a347259

/-- Complement the shared bounded prime word at odd positions between three and 262143. -/
def prefixComposites : Nat :=
  let mask := (1 <<< 131072)-1
  ((mask ^^^ (oddPrimes &&& mask)) >>> 1) <<< 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem prefixSieve : prefixComposites = FullSieve.fastOddComposites 131072 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem prefixGuards :
    Kronecker.fourGuards 18 17
      (FullSieve.primeInput 17 (FullSieve.primeFromComposite 17 prefixComposites))
      (FullSieve.semiFromComposite 17 prefixComposites)
      (FullSieve.primeFromComposite 17 prefixComposites) = 0 := by decide +kernel

theorem checked_prefix (P : Nat) (p : P.Prime) (bound : P ≤ 262143) :
    ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
  have bits {i : Nat} (hi : i < 2^17) :=
    FullSieve.sieve_input_bits (d:=17) (x:=prefixComposites) (by decide) prefixSieve hi
  exact Kronecker.ways_prime_range_of_fourGuards 18 17 _ _ _ (by decide) (by decide)
    (fun _ hi => (bits hi).1) (fun _ hi => (bits hi).2.1)
    (fun _ hi p => (bits hi).2.2.mpr p) prefixGuards P p (show P<262144 by omega)

end A347259.CappedTail

end

/- Source module CappedFull. -/
section

namespace A347259.CappedTail
open OMA.S_oeis_a347259

theorem checked_tail (k : Nat) (lo : 131072 ≤ k) (hi : k < 4194304) :
    2702 ≤ ways (2*k+1) :=
  Kronecker.ways_ge_of_tailMisses 23 22 131072 primeInput semis allOdds 2702
    (by decide) (by decide) prime_bit semi_bit tail_zero k lo hi (all_bit k hi)

theorem checked_through_8388607 (P : Nat) (p : P.Prime) (bound : P ≤ 8388607) :
    ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
  by_cases small : P ≤ 262143
  · exact checked_prefix P p small
  · have odd : P % 2 = 1 := by
      rcases p.eq_two_or_odd with eq | od
      · omega
      · exact od
    have decomp : 2*(P/2)+1 = P := by omega
    have lower := checked_tail (P/2) (by omega) (by omega)
    rw [decomp] at lower
    omega

end A347259.CappedTail

end

