import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace Erd1052BetaRefinement

/-- Every small odd prime is excluded from the unused part of a simple parent's p+1. -/
def Clean (p : ℕ) : Prop := ∀ d : ℕ, d.Prime → d ∣ p+1 → d = 2 ∨ 223 ≤ d

theorem clean_of_saturation {p : ℕ}
    (hsmall : ∀ d : ℕ, d.Prime → d ∣ p+1 → d < 223 →
      d=2 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=19 ∨ d=31)
    (h3 : ¬3 ∣ p+1) (h5 : ¬5 ∣ p+1) (h7 : ¬7 ∣ p+1)
    (h19 : ¬19 ∣ p+1) (h31 : ¬31 ∣ p+1) : Clean p := by
  intro d hd hv
  by_cases large : 223 ≤ d
  · exact Or.inr large
  · rcases hsmall d hd hv (by omega) with h|h|h|h|h|h
    · exact Or.inl h
    all_goals subst d; contradiction

/-- Below multiplier 446 the cofactor, after dividing by 2, is a power of 2. -/
theorem small_multiplier {p q : ℕ} (hp : p.Prime) (hq : 3 < q) (hqodd : q % 2 = 1)
    (hd : q ∣ p+1) (hclean : Clean p) (hlo : p+1 < 446*q) :
    ∃ j : Fin 8, p+1 = (2*2^(j:ℕ))*q := by
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  have ht : q ≤ p+1 := by rw [hm]; exact Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hm0)
  have hpo := hp.eq_two_or_odd
  have he : 2 ∣ m := by
    have px : (p+1)%2 = 0 := by rcases hpo with h|h <;> omega
    rw [hm, Nat.mul_mod, hqodd] at px
    simpa using (Nat.dvd_iff_mod_eq_zero.mpr (by simpa using px) : 2 ∣ m)
  obtain ⟨k,rfl⟩ := he
  have hpos : 0 < k := by
    by_contra! hk
    have hk0 : k=0 := by omega
    simp [hk0] at hm0
  have hmul : (2*k)*q < 446*q := by simpa [hm, Nat.mul_comm] using hlo
  have hk : k < 223 := by have := Nat.lt_of_mul_lt_mul_right hmul; omega
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) hpos.ne' (fun {d} hd hdk => by
    have hpd : d ∣ p+1 := by rw [hm]; exact (hdk.mul_left 2).mul_left q
    rcases hclean d hd hpd with h|h
    · exact h
    · have := Nat.le_of_dvd hpos hdk; omega)
  have hj : k.primeFactorsList.length < 8 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) h
    rw [← heq] at hh
    norm_num at hh
    omega
  exact ⟨⟨_, hj⟩, by simpa [← heq, Nat.mul_comm] using hm⟩

private theorem cutoff {p q threshold special : ℕ} (hp : p.Prime) (hp3 : p%3=1)
    (hq : 15<q) (hqodd : q%2=1) (hd : q ∣ p+1) (hclean : Clean p)
    (hb : threshold ≤ 446*q)
    (cert : ∀ j : Fin 8, let v := 2*2^(j:ℕ)*q-1
       threshold≤v+1 ∨ v=special ∨ v%3≠1 ∨ 5∣v ∨ 7∣v ∨ 11∣v ∨ 13∣v) :
    p=special ∨ threshold≤p+1 := by
  by_cases high : threshold ≤ p+1
  · exact Or.inr high
  obtain ⟨j,h⟩ := small_multiplier hp (by omega) hqodd hd hclean (by omega)
  have hv : 2*2^(j:ℕ)*q-1=p := by omega
  have result := cert j
  dsimp only at result
  rw [hv] at result
  have hsize := Nat.le_of_dvd (Nat.succ_pos p) hd
  rcases result with h|h|h|h|h|h|h
  · exact Or.inr h
  · exact Or.inl h
  · contradiction
  all_goals have hdiv := (Nat.dvd_prime hp).mp h; omega

theorem parent131071 {p : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hd : 131071 ∣ p+1)
    (hclean : Clean p) : p=4194271 ∨ 128*131071≤p+1 :=
  cutoff hp hp3 (by decide) (by decide) hd hclean (by decide) (by decide +kernel)

theorem parent4194271 {p : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hd : 4194271 ∣ p+1)
    (hclean : Clean p) : 8*4194271≤p+1 := by
  have h : p=0 ∨ 8*4194271≤p+1 :=
    cutoff hp hp3 (by decide) (by decide) hd hclean (by decide) (by decide +kernel)
  exact h.resolve_left hp.ne_zero

theorem parent524287 {p : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hd : 524287 ∣ p+1)
    (hclean : Clean p) : p=1048573 ∨ 8*524287≤p+1 :=
  cutoff hp hp3 (by decide) (by decide) hd hclean (by decide) (by decide +kernel)

theorem parent1048573 {p : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hd : 1048573 ∣ p+1)
    (hclean : Clean p) : 446*1048573≤p+1 := by
  have h : p=0 ∨ 446*1048573≤p+1 :=
    cutoff hp hp3 (by decide) (by decide) hd hclean (by decide) (by decide +kernel)
  exact h.resolve_left hp.ne_zero

def f (q : ℚ) : ℚ := (q+1)/q
def cap (q : ℚ) : ℚ := (q+1)/(q-1)
def tail131 : ℚ := f 4194271 * cap (8*4194271-1)
def tail524 : ℚ := f 1048573 * cap (446*1048573-1)

theorem alternate_bounds :
    cap (128*131071-1) ≤ tail131 ∧ cap (8*524287-1) ≤ tail524 ∧
      tail131 < cap 4194271 ∧ tail524 < cap 1048573 := by
  norm_num [cap, f, tail131, tail524]

def rest : ℚ := (281474976710657 / 281474976710656) *
  (f 3*f 5*f 19*f 607*(16931658/16931656)) *
  (f 7*f 223*(6220362/6220360)) *
  (f 31*f 3967*f 7933*f 63463*(1770236922/1770236920)) *
  (f 131071*f 524287*(536870912/536870911)) * (1+1/(125000*5000))

def newK : ℚ := rest*tail131*tail524
def oldK : ℚ := rest*cap 4194271*cap 1048573

theorem exact_threshold : 1-newK/2 =
    18601142530070714119777725209064045353020041131 /
    416096235067300612561619700335712141581451904296875 := by
  norm_num [newK, rest, f, cap, tail131, tail524]

theorem threshold_gain : (1128166489 / 10^15 : ℚ) < (oldK-newK)/2 := by
  norm_num [oldK, newK, rest, f, cap, tail131, tail524]

theorem reaches_two {D : ℚ} (h : D < 1-newK/2) : newK/(1-D) < 2 := by
  have hn : 0 < newK := by norm_num [newK, rest, f, cap, tail131, tail524]
  exact (div_lt_iff₀ (show 0 < 1-D by linarith)).mpr (by linarith)

theorem uncorrected_is_above_two : 2 < newK/(1-(25000/18749)/24999) := by
  norm_num [newK, rest, f, cap, tail131, tail524]

#print axioms parent131071
#print axioms parent4194271
#print axioms parent524287
#print axioms parent1048573
#print axioms alternate_bounds
#print axioms exact_threshold
#print axioms threshold_gain
#print axioms reaches_two
#print axioms uncorrected_is_above_two

end Erd1052BetaRefinement
