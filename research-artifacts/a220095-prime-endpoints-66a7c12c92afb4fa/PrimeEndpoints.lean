import Mathlib

namespace PrimeEndpoints

/-- Successive primes with no intervening prime. -/
def Consecutive (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧
  ∀ a : ℕ, p < a → a < q → ¬ a.Prime

def Good (k : ℕ) : Prop := ∃ a : ℕ, a.Prime ∧ (k : ℝ) - Real.sqrt k < a ∧ (a : ℝ) < k

theorem interval_iff (p k : ℕ) (h : p ≤ k) :
    (k : ℝ) - Real.sqrt k < p ↔ (k-p)^2 < k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left, Nat.cast_add]
  have hs := Real.sq_sqrt (show 0 ≤ (p : ℝ)+d by positivity)
  have h0 := Real.sqrt_nonneg ((p : ℝ)+d)
  constructor
  · intro hl
    have hlt : (d : ℝ) < Real.sqrt ((p : ℝ)+d) := by linarith
    have hsq := sq_lt_sq' (by linarith [show (0:ℝ) ≤ d by positivity]) hlt
    rw [hs] at hsq
    exact_mod_cast hsq
  · intro hl
    have hsq : (d : ℝ)^2 < p+d := by exact_mod_cast hl
    have := Real.lt_sqrt_of_sq_lt hsq
    linarith

/-- On a fixed prime gap, its lower endpoint is the only witness one needs to test. -/
theorem gap_iff {p k q : ℕ} (h : Consecutive p q) (hk : p < k) (hle : k ≤ q) :
    Good k ↔ (k-p)*(k-p-1) < p := by
  rcases h with ⟨hp,_,_,consec⟩
  have hl : Good k ↔ (k : ℝ)-Real.sqrt k < p := by
    constructor
    · rintro ⟨a,ha,ha1,ha2⟩
      have hak : a < k := by exact_mod_cast ha2
      have hap : a ≤ p := by by_contra! h; exact consec a h (hak.trans_le hle) ha
      exact ha1.trans_le (by exact_mod_cast hap)
    · intro hb
      exact ⟨p,hp,hb,by exact_mod_cast hk⟩
  rw [hl,interval_iff p k hk.le]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k-p≠0 by omega)
  have heq : k=p+(j+1) := by omega
  rw [hj,heq]
  simp only [Nat.succ_sub_one]
  constructor <;> intro hh <;> nlinarith only [hh]

theorem gap_test_mono {a b : ℕ} (h : a ≤ b) : a*(a-1) ≤ b*(b-1) :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

/-- The next prime ends the hardest test in its gap. -/
theorem of_endpoint {p k q : ℕ} (h : Consecutive p q) (hk : p < k) (hle : k ≤ q)
    (good : Good q) : Good k := by
  apply (gap_iff h hk hle).2
  exact (gap_test_mono (Nat.sub_le_sub_right hle p)).trans_lt ((gap_iff h h.2.2.1 le_rfl).1 good)

theorem bracket {k : ℕ} (hk : 2 < k) : ∃ p q, Consecutive p q ∧ p<k ∧ k≤q := by
  let p := Nat.findGreatest Nat.Prime (k-1)
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ k-1) Nat.prime_two
  have hpk : p < k := by have := Nat.findGreatest_le (P := Nat.Prime) (k-1); dsimp [p]; omega
  have hex : ∃ q : ℕ, k ≤ q ∧ q.Prime := Nat.exists_infinite_primes k
  let q := Nat.find hex
  have hq := Nat.find_spec hex
  change k≤q ∧ q.Prime at hq
  refine ⟨p,q,⟨hp,hq.2,hpk.trans_le hq.1,?_⟩,hpk,hq.1⟩
  intro a hpa haq ha
  by_cases ak : a < k
  · exact hpa.not_ge (Nat.le_findGreatest (by omega : a ≤ k-1) ha)
  · exact haq.not_ge (Nat.find_min' hex ⟨by omega,ha⟩)

/-- Visser's strong Andrica inequality suffices at the upper prime. -/
theorem of_strong_andrica {p q : ℕ} (h : Consecutive p q)
    (hgap : Real.sqrt q - Real.sqrt p < 1/2) : Good q := by
  have ppos : (0:ℝ) < p := by exact_mod_cast h.1.pos
  have pq : (p:ℝ) < q := by exact_mod_cast h.2.2.1
  have roots : Real.sqrt p < Real.sqrt q := Real.sqrt_lt_sqrt ppos.le pq
  have psq := Real.sq_sqrt ppos.le
  have qsq := Real.sq_sqrt (by linarith : (0:ℝ) ≤ q)
  have hn := Real.sqrt_nonneg (q:ℝ)
  have hp := Real.sqrt_nonneg (p:ℝ)
  have hprod := mul_lt_mul_of_pos_right hgap (by positivity : 0 < Real.sqrt q+Real.sqrt p)
  refine ⟨p,h.1,?_,pq⟩
  nlinarith only [hprod,psq,qsq,roots]

/-- For k>127 its preceding prime is at least 127, including when k itself is prime. -/
theorem prime_below_127 {p k q : ℕ} (h : Consecutive p q) (hk : 127<k) (hkq : k ≤ q) : 127 ≤ p := by
  by_contra! small
  exact h.2.2.2 127 small (hk.trans_le hkq) (by decide)

theorem tail_iff : (∀ k : ℕ, 127 < k → Good k) ↔
    ∀ p q : ℕ, 127 ≤ p → Consecutive p q → (q-p)*(q-p-1)<p := by
  constructor
  · intro all p q hp pq
    exact (gap_iff pq pq.2.2.1 le_rfl).1 (all q (hp.trans_lt pq.2.2.1))
  · intro gaps k hk
    obtain ⟨p,q,pq,pk,kq⟩ := bracket (show 2<k by omega)
    apply of_endpoint pq pk kq
    exact (gap_iff pq pq.2.2.1 le_rfl).2 (gaps p q (prime_below_127 pq hk kq) pq)

/-- Transfer any verified range of strong Andrica to all integer endpoints in range. -/
theorem bounded_of_andrica (B : ℕ)
    (h : ∀ p q : ℕ, 127 ≤ p → p < B → Consecutive p q → Real.sqrt q-Real.sqrt p<1/2) :
    ∀ k : ℕ, 127 < k → k ≤ B → Good k := by
  intro k hk kB
  obtain ⟨p,q,pq,pk,kq⟩ := bracket (show 2<k by omega)
  exact of_endpoint pq pk kq (of_strong_andrica pq (h p q (prime_below_127 pq hk kq) (pk.trans_le kB) pq))

def Listed (k : ℕ) : Prop := k=1 ∨ k=2 ∨ k=11 ∨ k=29 ∨ k=125 ∨ k=126 ∨ k=127

theorem finite_cases (k : ℕ) (hk : 0 < k) (le : k ≤ 127) (outside : ¬ Listed k) : Good k := by
  have finite : ∀ i : Fin 128, 0 < i.val →
      (i.val=1 ∨ i.val=2 ∨ i.val=11 ∨ i.val=29 ∨ i.val=125 ∨ i.val=126 ∨ i.val=127) ∨
        ∃ p : Fin 128, p.val.Prime ∧ p.val < i.val ∧ (i.val-p.val)^2 < i.val := by decide +kernel
  rcases finite ⟨k,by omega⟩ hk with hl | ⟨p,hp,hpk,hsq⟩
  · exact (outside hl).elim
  · exact ⟨p.val,hp,(interval_iff p.val k hpk.le).2 hsq,by exact_mod_cast hpk⟩

theorem catalog_iff : (∀ k : ℕ, 0 < k ∧ ¬ Good k → Listed k) ↔
    ∀ p q : ℕ, 127 ≤ p → Consecutive p q → (q-p)*(q-p-1)<p := by
  rw [← tail_iff]
  constructor
  · intro hl k hk
    by_contra hn
    have listed := hl k ⟨by omega,hn⟩
    unfold Listed at listed
    omega
  · intro ht k hyp
    by_contra outside
    by_cases le : k ≤ 127
    · exact hyp.2 (finite_cases k hyp.1 le outside)
    · exact hyp.2 (ht k (by omega))

/-- Records are strict and are measured amongst lower prime endpoints at least 127. -/
def RecordGap (p q : ℕ) : Prop :=
  ∀ r s : ℕ, 127 ≤ r → r < p → Consecutive r s → s-r < q-p

theorem bounds_from_records (records : ∀ p q : ℕ, 127 ≤ p → Consecutive p q → RecordGap p q →
    (q-p)*(q-p-1) < p) : ∀ p q : ℕ, 127 ≤ p → Consecutive p q → (q-p)*(q-p-1)<p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q hp pq
    by_cases rec : RecordGap p q
    · exact records p q hp pq rec
    · unfold RecordGap at rec
      push Not at rec
      obtain ⟨r,s,hr,hrp,rs,dom⟩ := rec
      exact (gap_test_mono dom).trans_lt ((ih r hrp s hr rs).trans hrp)

theorem catalog_iff_records : (∀ k : ℕ, 0 < k ∧ ¬ Good k → Listed k) ↔
    ∀ p q : ℕ, 127 ≤ p → Consecutive p q → RecordGap p q → (q-p)*(q-p-1)<p := by
  rw [catalog_iff]
  exact ⟨fun gaps p q hp pq _ => gaps p q hp pq, bounds_from_records⟩

end PrimeEndpoints

#print axioms PrimeEndpoints.interval_iff
#print axioms PrimeEndpoints.gap_iff
#print axioms PrimeEndpoints.of_strong_andrica
#print axioms PrimeEndpoints.bounded_of_andrica
#print axioms PrimeEndpoints.catalog_iff
#print axioms PrimeEndpoints.catalog_iff_records
