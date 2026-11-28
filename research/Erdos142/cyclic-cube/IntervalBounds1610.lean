import Cyclic1610
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! A cyclic progression-free alphabet can be placed below every digit of an
integer progression-free set. Iterating gives an explicit family of interval
constructions. -/

namespace DigitalProduct

private def pack {m : ℕ} (p : ZMod m × ℕ) : ℕ := p.1.val + m * p.2

private theorem cast_pack {m : ℕ} [NeZero m] (p : ZMod m × ℕ) :
    (pack p : ZMod m) = p.1 := by simp [pack]

private theorem pack_injective {m : ℕ} [NeZero m] : Function.Injective (@pack m) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  have low := congrArg (fun x : ℕ => (x : ZMod m)) h
  simp only [cast_pack] at low
  change d = e at low
  subst e
  change d.val + m*a = d.val + m*b at h
  have := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_left_cancel h)
  subst b
  rfl

/-- Place a copy of the cyclic low alphabet under every member of the
high set. Its integer span is less than the product of the two radix bounds. -/
theorem digit_step {m H : ℕ} [NeZero m] (D : Finset (ZMod m)) (A : Finset ℕ)
    (hD : ThreeAPFree (D : Set (ZMod m))) (hA : ThreeAPFree (A : Set ℕ))
    (bound : A ⊆ Finset.range H) :
    ∃ B : Finset ℕ, B ⊆ Finset.range (m*H) ∧ B.card = D.card*A.card ∧
      ThreeAPFree (B : Set ℕ) := by
  classical
  let B := (D ×ˢ A).image pack
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨d,a⟩, hda, rfl⟩ := Finset.mem_image.mp hx
    have ha := Finset.mem_range.mp (bound (Finset.mem_product.mp hda).2)
    have h₁ := Nat.add_lt_add_right (ZMod.val_lt d) (m*a)
    have h₂ := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ha)
    simpa only [Finset.mem_range, pack] using
      (h₁.trans_le (by simpa [Nat.mul_succ, Nat.add_comm] using h₂) : d.val + m*a < m*H)
  · rw [Finset.card_image_of_injective _ pack_injective, Finset.card_product]
  · intro x hx y hy z hz eq
    obtain ⟨⟨d,a⟩, hda, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨e,b⟩, heb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨f,c⟩, hfc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hd,ha⟩ := Finset.mem_product.mp hda
    obtain ⟨he,hb⟩ := Finset.mem_product.mp heb
    obtain ⟨hf,hc⟩ := Finset.mem_product.mp hfc
    have low := congrArg (fun x : ℕ => (x : ZMod m)) eq
    simp only [Nat.cast_add, cast_pack] at low
    have de : d = e := hD hd he hf low
    subst e
    have df : f = d := add_left_cancel low
    subst f
    change (d.val+m*a) + (d.val+m*c) = (d.val+m*b) + (d.val+m*b) at eq
    have hi : m*(a+c) = m*(b+b) := by
      simp only [Nat.mul_add]
      omega
    have ab : a = b := hA ha hb hc (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) hi)
    subst b
    rfl

/-- The t-digit integers with alphabet D form a progression-free subset of
the range below m^t, of cardinality |D|^t. -/
theorem digit_powers {m : ℕ} [NeZero m] (D : Finset (ZMod m))
    (hD : ThreeAPFree (D : Set (ZMod m))) (t : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (m^t) ∧ A.card = D.card^t ∧
      ThreeAPFree (A : Set ℕ) := by
  induction t with
  | zero => exact ⟨{0}, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨A,hA,cardA,freeA⟩ := ih
    obtain ⟨B,hB,cardB,freeB⟩ := digit_step D A hD freeA hA
    exact ⟨B, by simpa only [pow_succ', Nat.mul_comm] using hB,
      by simpa only [cardA, pow_succ'] using cardB, freeB⟩

end DigitalProduct

/-! Finite interval bounds for the extremal function used in Erdős problem 142. -/

namespace DigitalProduct

/-- Three-term progression freeness already excludes every longer progression. -/
theorem no_long_prog {S : Set ℕ} (hs : ThreeAPFree S) {k : ℕ} (hk : 3 ≤ k) :
    S.IsAPOfLengthFree k := by
  rintro T hT ⟨a, d, card, repr⟩
  have term (j : ℕ) (hj : j < k) : a + j * d ∈ S := by
    apply hT
    rw [repr]
    exact ⟨j, by exact_mod_cast hj, by simp⟩
  have ha : a ∈ S := by simpa using term 0 (by omega)
  have hb : a+d ∈ S := by simpa using term 1 (by omega)
  have hc : a+2*d ∈ S := term 2 (by omega)
  have eq := hs ha hb hc (by omega)
  have hd : d = 0 := by omega
  subst d
  have single : T = {a} := by
    rw [repr]
    ext x
    constructor
    · rintro ⟨j, _, rfl⟩
      simp
    · intro h
      obtain rfl : x = a := h
      exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
  rw [single] at card
  simp [← card]

/-- Translating the zero-based interval by one gives a feasible set for maxCard. -/
theorem interval_card_le_maxCard {A : Finset ℕ} {N k : ℕ}
    (hA : A ⊆ Finset.range N) (free : ThreeAPFree (A : Set ℕ)) (hk : 3 ≤ k) :
    A.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  let B := A.map ⟨Nat.succ, Nat.succ_injective⟩
  have admissible : B ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    have h := Finset.mem_range.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, h⟩
  have Bfree : ThreeAPFree (B : Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (show x ∈ B from hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show y ∈ B from hy)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp (show z ∈ B from hz)
    change a.succ + c.succ = b.succ + b.succ at eq
    exact congrArg Nat.succ (@free a ha b hb c hc (by omega))
  change A.card ≤ sSup _
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro x ⟨U, hu, _, rfl⟩
    exact Finset.card_le_card hu
  · exact ⟨B, admissible, no_long_prog Bfree hk, Finset.card_map _⟩

end DigitalProduct

/-!
# Interval lower bounds from progression-free cyclic digits

`Set.IsAPOfLengthFree.maxCard` is the extremal function denoted by `Erdos142.r`
in the Formal Conjectures statement of Erdős problem 142.
-/

namespace DigitalProduct

/-- An optimal ordinary high digit set can be combined with any number of
cyclic low digits. This also applies at interval lengths between powers. -/
theorem with_optimal_high {m : ℕ} [NeZero m] (D : Finset (ZMod m))
    (free : ThreeAPFree (D : Set (ZMod m))) (H t : ℕ) {k N : ℕ} (hk : 3 ≤ k)
    (hN : m^t * H ≤ N) :
    D.card^t * rothNumberNat H ≤ Set.IsAPOfLengthFree.maxCard k N := by
  have builds (j : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.range (m^j * H) ∧
      A.card = D.card^j * rothNumberNat H ∧ ThreeAPFree (A : Set ℕ) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using rothNumberNat_spec H
    | succ j ih =>
      obtain ⟨A, hA, size, hfree⟩ := ih
      obtain ⟨B, hB, count, good⟩ := digit_step D A free hfree hA
      refine ⟨B, ?_, ?_, good⟩
      · simpa only [pow_succ', Nat.mul_assoc] using hB
      · rw [count, size, pow_succ', Nat.mul_assoc]
  obtain ⟨A, hA, size, hfree⟩ := builds t
  rw [← size]
  apply interval_card_le_maxCard (free := hfree) (hk := hk)
  exact hA.trans (Finset.range_mono hN)

/-- An arbitrary cyclic digit set yields interval bounds for all powers and for
every forbidden progression length at least three. -/
theorem cyclic_seed_le_maxCard {m : ℕ} [NeZero m] (D : Finset (ZMod m))
    (free : ThreeAPFree (D : Set (ZMod m))) {k t N : ℕ} (hk : 3 ≤ k)
    (hN : m^t ≤ N) : D.card^t ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A, hA, size, hfree⟩ := digit_powers D free t
  rw [← size]
  apply interval_card_le_maxCard (free := hfree) (hk := hk)
  exact hA.trans (Finset.range_mono hN)

/-- The certified 1,610-point alphabet gives a lower bound for the exact
extremal function in Erdős problem 142 on every interval of sufficient length. -/
theorem explicit_interval_bound {k t N : ℕ} (hk : 3 ≤ k) (hN : 75625^t ≤ N) :
    1610^t ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨D, size, free⟩ := ExplicitCyclic1610.certificate
  simpa only [size] using cyclic_seed_le_maxCard D free hk hN

/-- Every choice of high interval gives a further explicit lower bound. -/
theorem explicit_with_high (H t : ℕ) {k N : ℕ} (hk : 3 ≤ k)
    (hN : 75625^t * H ≤ N) :
    1610^t * rothNumberNat H ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨D, size, free⟩ := ExplicitCyclic1610.certificate
  simpa only [size] using with_optimal_high D free H t hk hN

end DigitalProduct
