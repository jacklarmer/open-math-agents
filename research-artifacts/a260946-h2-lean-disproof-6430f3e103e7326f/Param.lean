import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic

namespace A260946

private theorem oddLeg {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hco : Int.gcd x y = 1) (ho : x % 2 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n : ℕ, n < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      z = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      x = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ y = ((2 * m * n : ℕ) : ℤ) := by
  obtain ⟨m, n, ex, ey, ez, hcop, hp, hm⟩ :=
    PythagoreanTriple.coprime_classification' h hco ho hz
  have hn : 0 < n := by
    by_contra! hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by omega) hn
    omega
  have hnm : n < m := by
    by_contra! hnm
    have hsq := mul_self_le_mul_self hm hnm
    nlinarith
  lift m to ℕ using hm
  lift n to ℕ using hn.le
  have hlt : n < m := by exact_mod_cast hnm
  have hnpos : 0 < n := by exact_mod_cast hn
  have hs : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hlt.le 2
  refine ⟨m, n, hlt, hnpos, hcop, ?_, ?_, ?_, ?_⟩
  · rcases hp with ⟨hm, hn⟩ | ⟨hm, hn⟩ <;> omega
  · exact_mod_cast ez
  · simpa [Nat.cast_sub hs] using ex
  · exact_mod_cast ey

private theorem primitive {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hco : Int.gcd x y = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n : ℕ, n < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      z = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      ((x = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ y = ((2 * m * n : ℕ) : ℤ)) ∨
       (y = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ x = ((2 * m * n : ℕ) : ℤ))) := by
  rcases h.even_odd_of_coprime hco with hpar | hpar
  · obtain ⟨m, n, hnm, hn, co, par, ez, ey, ex⟩ :=
      oddLeg h.symm (by rwa [Int.gcd_comm]) hpar.2 hy hx hz
    exact ⟨m, n, hnm, hn, co, par, ez, Or.inr ⟨ey, ex⟩⟩
  · obtain ⟨m, n, hnm, hn, co, par, ez, ex, ey⟩ :=
      oddLeg h hco hpar.1 hx hy hz
    exact ⟨m, n, hnm, hn, co, par, ez, Or.inl ⟨ex, ey⟩⟩

theorem param {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : c < 12437) :
    ∃ m n k : ℕ, n < m ∧ 0 < n ∧ m < 112 ∧ Nat.Coprime m n ∧
      m % 2 ≠ n % 2 ∧ 0 < k ∧ k * (m ^ 2 + n ^ 2) = c ∧
      a = min (k * (m ^ 2 - n ^ 2)) (k * (2 * m * n)) ∧
      b = max (k * (m ^ 2 - n ^ 2)) (k * (2 * m * n)) := by
  have ab : PythagoreanTriple (a : ℤ) b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [sq] using h : a*a+b*b=c*c)
  let k := Int.gcd (a : ℤ) b
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hzero
    obtain ⟨az, _⟩ := Int.gcd_eq_zero_iff.mp hzero
    omega
  have posk : 0 < (k : ℤ) := by exact_mod_cast hk
  have recovery (q : ℕ) (d : (k : ℤ) ∣ (q : ℤ)) :
      (k : ℤ) * ((q : ℤ) / k) = (q : ℤ) := Int.mul_ediv_cancel' d
  have qa := recovery a (Int.gcd_dvd_left ..)
  have qb := recovery b (Int.gcd_dvd_right ..)
  have qc := recovery c ab.gcd_dvd
  have positive (q : ℕ) (hq : 0 < q) (eqn : (k : ℤ) * ((q : ℤ) / k) = (q : ℤ)) :
      0 < (q : ℤ) / k := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos posk.le hn
    omega
  have pc : 0 < c := by nlinarith
  obtain ⟨m, n, hnm, hn, co, parity, ez, legs⟩ :=
    primitive ab.normalize (Int.gcd_div_gcd_div_gcd hk)
      (positive a ha qa) (positive b (ha.trans hab) qb) (positive c pc qc)
  have scaled (q r : ℕ) (qr : (q : ℤ) / k = (r : ℤ))
      (eqn : (k : ℤ) * ((q : ℤ) / k) = (q : ℤ)) : k*r=q := by
    rw [qr] at eqn
    exact_mod_cast eqn
  have hip := scaled c _ ez qc
  have below : m < 112 := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    have hl := Nat.le_mul_of_pos_left (m^2+n^2) hk
    norm_num at hs
    omega
  refine ⟨m, n, k, hnm, hn, below, co, parity, hk, hip, ?_⟩
  rcases legs with ⟨xa, yb⟩ | ⟨yb, xa⟩
  · have leq := scaled a _ xa qa
    have req := scaled b _ yb qb
    rw [leq, req, min_eq_left hab.le, max_eq_right hab.le]
    exact ⟨rfl, rfl⟩
  · have leq := scaled b _ yb qb
    have req := scaled a _ xa qa
    rw [leq, req, min_eq_right hab.le, max_eq_left hab.le]
    exact ⟨rfl, rfl⟩

end A260946
