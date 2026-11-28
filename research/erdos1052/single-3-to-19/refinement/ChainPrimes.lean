import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! # Certified prime factors for the residual exponent-19 sieve

The Cunningham Project's main tables supply candidate factors at exponents
173, 269, 292, 347, 353 and 383. The proofs below verify primality by Lucas'
criterion and exact modular powers.
-/
namespace E1052Residual
private theorem zmod_nat_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    ((c : ℕ) : ZMod p) ≠ 1 := by
  intro he
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he)

theorem prime_32873221 : Nat.Prime 32873221 := by
  apply lucas_primality 32873221 (6 : ZMod 32873221)
  · rw [show 32873221-1 = 32873220 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 32873221-1 = [2^2, 3^2, 5^1, 181^1, 1009^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (6 : ZMod 32873221) ^ ((32873221-1)/2) = (32873220 : ℕ) := by
        rw [show (32873221-1)/2 = 16436610 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (6 : ZMod 32873221) ^ ((32873221-1)/3) = (6771065 : ℕ) := by
        rw [show (32873221-1)/3 = 10957740 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (6 : ZMod 32873221) ^ ((32873221-1)/5) = (4733423 : ℕ) := by
        rw [show (32873221-1)/5 = 6574644 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (6 : ZMod 32873221) ^ ((32873221-1)/181) = (28483528 : ℕ) := by
        rw [show (32873221-1)/181 = 181620 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (6 : ZMod 32873221) ^ ((32873221-1)/1009) = (8868615 : ℕ) := by
        rw [show (32873221-1)/1009 = 32580 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_4220269 : Nat.Prime 4220269 := by
  apply lucas_primality 4220269 (14 : ZMod 4220269)
  · rw [show 4220269-1 = 4220268 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 4220269-1 = [2^2, 3^1, 13^2, 2081^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (14 : ZMod 4220269) ^ ((4220269-1)/2) = (4220268 : ℕ) := by
        rw [show (4220269-1)/2 = 2110134 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (14 : ZMod 4220269) ^ ((4220269-1)/3) = (1220992 : ℕ) := by
        rw [show (4220269-1)/3 = 1406756 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (14 : ZMod 4220269) ^ ((4220269-1)/13) = (898974 : ℕ) := by
        rw [show (4220269-1)/13 = 324636 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (14 : ZMod 4220269) ^ ((4220269-1)/2081) = (2602410 : ℕ) := by
        rw [show (4220269-1)/2081 = 2028 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_369054083513 : Nat.Prime 369054083513 := by
  apply lucas_primality 369054083513 (3 : ZMod 369054083513)
  · rw [show 369054083513-1 = 369054083512 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 369054083513-1 = [2^3, 17^1, 643^1, 4220269^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 369054083513) ^ ((369054083513-1)/2) = (369054083512 : ℕ) := by
        rw [show (369054083513-1)/2 = 184527041756 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 369054083513) ^ ((369054083513-1)/17) = (271010599587 : ℕ) := by
        rw [show (369054083513-1)/17 = 21709063736 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 369054083513) ^ ((369054083513-1)/643) = (53075430438 : ℕ) := by
        rw [show (369054083513-1)/643 = 573956584 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_4220269).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 369054083513) ^ ((369054083513-1)/4220269) = (213836757029 : ℕ) := by
        rw [show (369054083513-1)/4220269 = 87448 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  apply lucas_primality 424255915796187428893811 (7 : ZMod 424255915796187428893811)
  · rw [show 424255915796187428893811-1 = 424255915796187428893810 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 424255915796187428893811-1 = [2^1, 5^1, 13^1, 269^1, 32873221^1, 369054083513^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/2) = (424255915796187428893810 : ℕ) := by
        rw [show (424255915796187428893811-1)/2 = 212127957898093714446905 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/5) = (567580892332317598252 : ℕ) := by
        rw [show (424255915796187428893811-1)/5 = 84851183159237485778762 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/13) = (392354055340458269836995 : ℕ) := by
        rw [show (424255915796187428893811-1)/13 = 32635070445860571453370 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/269) = (424255915796187420505203 : ℕ) := by
        rw [show (424255915796187428893811-1)/269 = 1577159538275789698490 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_32873221).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/32873221) = (269965585924723862185407 : ℕ) := by
        rw [show (424255915796187428893811-1)/32873221 = 12905821300449610 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_369054083513).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 424255915796187428893811) ^ ((424255915796187428893811-1)/369054083513) = (178188638043881412347579 : ℕ) := by
        rw [show (424255915796187428893811-1)/369054083513 = 1149576538370 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1416167 : Nat.Prime 1416167 := by
  apply lucas_primality 1416167 (5 : ZMod 1416167)
  · rw [show 1416167-1 = 1416166 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1416167-1 = [2^1, 71^1, 9973^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1416167) ^ ((1416167-1)/2) = (1416166 : ℕ) := by
        rw [show (1416167-1)/2 = 708083 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1416167) ^ ((1416167-1)/71) = (1150776 : ℕ) := by
        rw [show (1416167-1)/71 = 19946 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1416167) ^ ((1416167-1)/9973) = (966717 : ℕ) := by
        rw [show (1416167-1)/9973 = 142 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617)
  · rw [show 19602880710043505617-1 = 19602880710043505616 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 19602880710043505617-1 = [2^4, 3^3, 7^1, 73^1, 2347^1, 26717^1, 1416167^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/2) = (19602880710043505616 : ℕ) := by
        rw [show (19602880710043505617-1)/2 = 9801440355021752808 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/3) = (4941238039005650678 : ℕ) := by
        rw [show (19602880710043505617-1)/3 = 6534293570014501872 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/7) = (18155219356987506185 : ℕ) := by
        rw [show (19602880710043505617-1)/7 = 2800411530006215088 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/73) = (15787037513506703924 : ℕ) := by
        rw [show (19602880710043505617-1)/73 = 268532612466349392 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/2347) = (11069746094553276543 : ℕ) := by
        rw [show (19602880710043505617-1)/2347 = 8352313894351728 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/26717) = (15371605479806332038 : ℕ) := by
        rw [show (19602880710043505617-1)/26717 = 733723124229648 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_1416167).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (11 : ZMod 19602880710043505617) ^ ((19602880710043505617-1)/1416167) = (3416496384498556845 : ℕ) := by
        rw [show (19602880710043505617-1)/1416167 = 13842209788848 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_730753 : Nat.Prime 730753 := by
  apply lucas_primality 730753 (5 : ZMod 730753)
  · rw [show 730753-1 = 730752 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 730753-1 = [2^7, 3^1, 11^1, 173^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 730753) ^ ((730753-1)/2) = (730752 : ℕ) := by
        rw [show (730753-1)/2 = 365376 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 730753) ^ ((730753-1)/3) = (280300 : ℕ) := by
        rw [show (730753-1)/3 = 243584 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 730753) ^ ((730753-1)/11) = (17373 : ℕ) := by
        rw [show (730753-1)/11 = 66432 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 730753) ^ ((730753-1)/173) = (705015 : ℕ) := by
        rw [show (730753-1)/173 = 4224 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1505447 : Nat.Prime 1505447 := by
  apply lucas_primality 1505447 (5 : ZMod 1505447)
  · rw [show 1505447-1 = 1505446 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1505447-1 = [2^1, 19^1, 173^1, 229^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1505447) ^ ((1505447-1)/2) = (1505446 : ℕ) := by
        rw [show (1505447-1)/2 = 752723 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1505447) ^ ((1505447-1)/19) = (395910 : ℕ) := by
        rw [show (1505447-1)/19 = 79234 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1505447) ^ ((1505447-1)/173) = (525470 : ℕ) := by
        rw [show (1505447-1)/173 = 8702 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 1505447) ^ ((1505447-1)/229) = (1221243 : ℕ) := by
        rw [show (1505447-1)/229 = 6574 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_635021 : Nat.Prime 635021 := by
  apply lucas_primality 635021 (2 : ZMod 635021)
  · rw [show 635021-1 = 635020 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 635021-1 = [2^2, 5^1, 31751^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 635021) ^ ((635021-1)/2) = (635020 : ℕ) := by
        rw [show (635021-1)/2 = 317510 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 635021) ^ ((635021-1)/5) = (450892 : ℕ) := by
        rw [show (635021-1)/5 = 127004 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 635021) ^ ((635021-1)/31751) = (413555 : ℕ) := by
        rw [show (635021-1)/31751 = 20 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_35374479827 : Nat.Prime 35374479827 := by
  apply lucas_primality 35374479827 (7 : ZMod 35374479827)
  · rw [show 35374479827-1 = 35374479826 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 35374479827-1 = [2^1, 7^1, 23^1, 173^1, 635021^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 35374479827) ^ ((35374479827-1)/2) = (35374479826 : ℕ) := by
        rw [show (35374479827-1)/2 = 17687239913 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 35374479827) ^ ((35374479827-1)/7) = (16285941327 : ℕ) := by
        rw [show (35374479827-1)/7 = 5053497118 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 35374479827) ^ ((35374479827-1)/23) = (12909266343 : ℕ) := by
        rw [show (35374479827-1)/23 = 1538020862 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 35374479827) ^ ((35374479827-1)/173) = (1474550170 : ℕ) := by
        rw [show (35374479827-1)/173 = 204476762 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_635021).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 35374479827) ^ ((35374479827-1)/635021) = (16123704047 : ℕ) := by
        rw [show (35374479827-1)/635021 = 55706 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_47635010587 : Nat.Prime 47635010587 := by
  apply lucas_primality 47635010587 (3 : ZMod 47635010587)
  · rw [show 47635010587-1 = 47635010586 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 47635010587-1 = [2^1, 3^2, 173^1, 2437^1, 6277^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 47635010587) ^ ((47635010587-1)/2) = (47635010586 : ℕ) := by
        rw [show (47635010587-1)/2 = 23817505293 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 47635010587) ^ ((47635010587-1)/3) = (40922807174 : ℕ) := by
        rw [show (47635010587-1)/3 = 15878336862 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 47635010587) ^ ((47635010587-1)/173) = (47601456155 : ℕ) := by
        rw [show (47635010587-1)/173 = 275346882 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 47635010587) ^ ((47635010587-1)/2437) = (30710277692 : ℕ) := by
        rw [show (47635010587-1)/2437 = 19546578 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 47635010587) ^ ((47635010587-1)/6277) = (35717200669 : ℕ) := by
        rw [show (47635010587-1)/6277 = 7588818 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1676281 : Nat.Prime 1676281 := by
  apply lucas_primality 1676281 (7 : ZMod 1676281)
  · rw [show 1676281-1 = 1676280 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1676281-1 = [2^3, 3^1, 5^1, 61^1, 229^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 1676281) ^ ((1676281-1)/2) = (1676280 : ℕ) := by
        rw [show (1676281-1)/2 = 838140 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 1676281) ^ ((1676281-1)/3) = (718726 : ℕ) := by
        rw [show (1676281-1)/3 = 558760 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 1676281) ^ ((1676281-1)/5) = (1506553 : ℕ) := by
        rw [show (1676281-1)/5 = 335256 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 1676281) ^ ((1676281-1)/61) = (525001 : ℕ) := by
        rw [show (1676281-1)/61 = 27480 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 1676281) ^ ((1676281-1)/229) = (356389 : ℕ) := by
        rw [show (1676281-1)/229 = 7320 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_70084436712553223 : Nat.Prime 70084436712553223 := by
  apply lucas_primality 70084436712553223 (5 : ZMod 70084436712553223)
  · rw [show 70084436712553223-1 = 70084436712553222 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 70084436712553223-1 = [2^1, 173^1, 3181^1, 37987^1, 1676281^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 70084436712553223) ^ ((70084436712553223-1)/2) = (70084436712553222 : ℕ) := by
        rw [show (70084436712553223-1)/2 = 35042218356276611 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 70084436712553223) ^ ((70084436712553223-1)/173) = (4503599627370496 : ℕ) := by
        rw [show (70084436712553223-1)/173 = 405112350939614 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 70084436712553223) ^ ((70084436712553223-1)/3181) = (25063569565806733 : ℕ) := by
        rw [show (70084436712553223-1)/3181 = 22032202676062 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 70084436712553223) ^ ((70084436712553223-1)/37987) = (54191323626226478 : ℕ) := by
        rw [show (70084436712553223-1)/37987 = 1844958451906 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_1676281).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 70084436712553223) ^ ((70084436712553223-1)/1676281) = (64078222363299230 : ℕ) := by
        rw [show (70084436712553223-1)/1676281 = 41809479862 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_179299534877 : Nat.Prime 179299534877 := by
  apply lucas_primality 179299534877 (2 : ZMod 179299534877)
  · rw [show 179299534877-1 = 179299534876 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 179299534877-1 = [2^2, 7^1, 11^1, 53^1, 73^1, 379^1, 397^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/2) = (179299534876 : ℕ) := by
        rw [show (179299534877-1)/2 = 89649767438 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/7) = (97433609777 : ℕ) := by
        rw [show (179299534877-1)/7 = 25614219268 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/11) = (143566895690 : ℕ) := by
        rw [show (179299534877-1)/11 = 16299957716 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/53) = (154769305081 : ℕ) := by
        rw [show (179299534877-1)/53 = 3383010092 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/73) = (67327353113 : ℕ) := by
        rw [show (179299534877-1)/73 = 2456158012 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/379) = (102841375754 : ℕ) := by
        rw [show (179299534877-1)/379 = 473085844 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 179299534877) ^ ((179299534877-1)/397) = (31482535414 : ℕ) := by
        rw [show (179299534877-1)/397 = 451636108 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_155285743288572277679887 : Nat.Prime 155285743288572277679887 := by
  apply lucas_primality 155285743288572277679887 (7 : ZMod 155285743288572277679887)
  · rw [show 155285743288572277679887-1 = 155285743288572277679886 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 155285743288572277679887-1 = [2^1, 3^1, 7^1, 37^2, 83^1, 173^1, 1049^1, 179299534877^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/2) = (155285743288572277679886 : ℕ) := by
        rw [show (155285743288572277679887-1)/2 = 77642871644286138839943 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/3) = (45173811239863550073009 : ℕ) := by
        rw [show (155285743288572277679887-1)/3 = 51761914429524092559962 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/7) = (145819477496274857736139 : ℕ) := by
        rw [show (155285743288572277679887-1)/7 = 22183677612653182525698 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/37) = (136566097260737592495614 : ℕ) := by
        rw [show (155285743288572277679887-1)/37 = 4196911980772223721078 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/83) = (120156020248387100991375 : ℕ) := by
        rw [show (155285743288572277679887-1)/83 = 1870912569741834670842 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/173) = (64 : ℕ) := by
        rw [show (155285743288572277679887-1)/173 = 897605452535099870982 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/1049) = (139924100744100887877009 : ℕ) := by
        rw [show (155285743288572277679887-1)/1049 = 148032167100640874814 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_179299534877).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 155285743288572277679887) ^ ((155285743288572277679887-1)/179299534877) = (75604042182166458491079 : ℕ) := by
        rw [show (155285743288572277679887-1)/179299534877 = 866068857318 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_110491 : Nat.Prime 110491 := by
  apply lucas_primality 110491 (2 : ZMod 110491)
  · rw [show 110491-1 = 110490 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 110491-1 = [2^1, 3^1, 5^1, 29^1, 127^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 110491) ^ ((110491-1)/2) = (110490 : ℕ) := by
        rw [show (110491-1)/2 = 55245 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 110491) ^ ((110491-1)/3) = (67364 : ℕ) := by
        rw [show (110491-1)/3 = 36830 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 110491) ^ ((110491-1)/5) = (63211 : ℕ) := by
        rw [show (110491-1)/5 = 22098 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 110491) ^ ((110491-1)/29) = (765 : ℕ) := by
        rw [show (110491-1)/29 = 3810 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 110491) ^ ((110491-1)/127) = (64525 : ℕ) := by
        rw [show (110491-1)/127 = 870 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_28046273581 : Nat.Prime 28046273581 := by
  apply lucas_primality 28046273581 (2 : ZMod 28046273581)
  · rw [show 28046273581-1 = 28046273580 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 28046273581-1 = [2^2, 3^2, 5^1, 13^1, 307^1, 39041^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/2) = (28046273580 : ℕ) := by
        rw [show (28046273581-1)/2 = 14023136790 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/3) = (22251013166 : ℕ) := by
        rw [show (28046273581-1)/3 = 9348757860 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/5) = (22358905908 : ℕ) := by
        rw [show (28046273581-1)/5 = 5609254716 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/13) = (6871355745 : ℕ) := by
        rw [show (28046273581-1)/13 = 2157405660 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/307) = (8310140850 : ℕ) := by
        rw [show (28046273581-1)/307 = 91355940 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 28046273581) ^ ((28046273581-1)/39041) = (18298241638 : ℕ) := by
        rw [show (28046273581-1)/39041 = 718380 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 := by
  apply lucas_primality 1643464247728189221623609 (3 : ZMod 1643464247728189221623609)
  · rw [show 1643464247728189221623609-1 = 1643464247728189221623608 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1643464247728189221623609-1 = [2^3, 17^1, 173^1, 22541^1, 110491^1, 28046273581^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/2) = (1643464247728189221623608 : ℕ) := by
        rw [show (1643464247728189221623609-1)/2 = 821732123864094610811804 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/17) = (291555683615566311676479 : ℕ) := by
        rw [show (1643464247728189221623609-1)/17 = 96674367513422895389624 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/173) = (4194304 : ℕ) := by
        rw [show (1643464247728189221623609-1)/173 = 9499793339469301859096 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/22541) = (714575637068173386075171 : ℕ) := by
        rw [show (1643464247728189221623609-1)/22541 = 72909997237398040088 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_110491).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/110491) = (178427696342233853775396 : ℕ) := by
        rw [show (1643464247728189221623609-1)/110491 = 14874191090027144488 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_28046273581).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1643464247728189221623609) ^ ((1643464247728189221623609-1)/28046273581) = (1058537451063726728928090 : ℕ) := by
        rw [show (1643464247728189221623609-1)/28046273581 = 58598310502168 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 := by
  apply lucas_primality 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443)
  · rw [show 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1 = 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606442 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1 = [2^1, 347^1, 4153^1, 730753^1, 1505447^1, 35374479827^1, 47635010587^1, 70084436712553223^1, 155285743288572277679887^1, 1643464247728189221623609^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/2) = (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606442 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/2 = 47781221166459823158558768652126811266595103941005856744533100820560893251843433501458719856460951803221 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/347) = (295147905179352825856 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/347 = 275396087414754023968638436035313033236859388708967474031891071011878347272872815570367261420524217886 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/4153) = (74797293787698466550751863501757396910657567963487480625152498631695589161160249376584218422897450991778 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/4153 = 23010460470243112525190834891464874195326320222011007341455863626564359861229681435809641154086661114 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_730753).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/730753) = (32541282119383636475833603355699798712820715194565271724134958738894487231181265573558099891549724164134 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/730753 = 130772562456698291101257931618828280599860976119169833704502344350446438815423086874658659920550314 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_1505447).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/1505447) = (28613855188095900229276816659869554853989989587960776396589459205384840468455481894703443201519013052741 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/1505447 = 63477785888788941966816193000652711475854153538458486741191288461913163667460141076316495840054086 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_35374479827).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/35374479827) = (5787781112995194852964444892620204404624229725688165730830993319458933250484764351772718054285457720119 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/35374479827 = 2701451520991142751740385536560263793506387773293538117559559772438368765718242740873461147246 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_47635010587).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/47635010587) = (13852109047059171500480485738715756626307602158531106897892820855629330643549769120255469894161377114972 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/47635010587 = 2006138786479024118057923783457846689723256088630198449903541776263776659999650836288738027166 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_70084436712553223).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/70084436712553223) = (62931673970413538746766529349926070678504744039875963370370673208247039552507785073889486433836373666996 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/70084436712553223 = 1363533001269066524213465815356508195351495719511673329015865732696018849832538515198854 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_155285743288572277679887).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/155285743288572277679887) = (75134861385319161114679106953695567577277333364346609619566247886244669224396481010703929437225754777865 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/155285743288572277679887 = 615397397785146428799856951317872592976325069779811900630357740743364600116099766 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_1643464247728189221623609).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443) ^ ((95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/1643464247728189221623609) = (42081577357977622002035050103974842816381499524525597922964868693950441037044553862973460117423412110823 : ℕ) := by
        rw [show (95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443-1)/1643464247728189221623609 = 58146955411423477176677745056351683940160605230824674265581295625654125614687738 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1325771 : Nat.Prime 1325771 := by
  apply lucas_primality 1325771 (2 : ZMod 1325771)
  · rw [show 1325771-1 = 1325770 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1325771-1 = [2^1, 5^1, 233^1, 569^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 1325771) ^ ((1325771-1)/2) = (1325770 : ℕ) := by
        rw [show (1325771-1)/2 = 662885 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 1325771) ^ ((1325771-1)/5) = (1296747 : ℕ) := by
        rw [show (1325771-1)/5 = 265154 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 1325771) ^ ((1325771-1)/233) = (270325 : ℕ) := by
        rw [show (1325771-1)/233 = 5690 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 1325771) ^ ((1325771-1)/569) = (849559 : ℕ) := by
        rw [show (1325771-1)/569 = 2330 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_431833 : Nat.Prime 431833 := by
  apply lucas_primality 431833 (5 : ZMod 431833)
  · rw [show 431833-1 = 431832 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 431833-1 = [2^3, 3^1, 19^1, 947^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 431833) ^ ((431833-1)/2) = (431832 : ℕ) := by
        rw [show (431833-1)/2 = 215916 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 431833) ^ ((431833-1)/3) = (199890 : ℕ) := by
        rw [show (431833-1)/3 = 143944 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 431833) ^ ((431833-1)/19) = (247033 : ℕ) := by
        rw [show (431833-1)/19 = 22728 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 431833) ^ ((431833-1)/947) = (379982 : ℕ) := by
        rw [show (431833-1)/947 = 456 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_22165207135937 : Nat.Prime 22165207135937 := by
  apply lucas_primality 22165207135937 (3 : ZMod 22165207135937)
  · rw [show 22165207135937-1 = 22165207135936 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 22165207135937-1 = [2^6, 659^1, 1217^1, 431833^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 22165207135937) ^ ((22165207135937-1)/2) = (22165207135936 : ℕ) := by
        rw [show (22165207135937-1)/2 = 11082603567968 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 22165207135937) ^ ((22165207135937-1)/659) = (2114190080833 : ℕ) := by
        rw [show (22165207135937-1)/659 = 33634608704 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 22165207135937) ^ ((22165207135937-1)/1217) = (18628637709368 : ℕ) := by
        rw [show (22165207135937-1)/1217 = 18212988608 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_431833).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 22165207135937) ^ ((22165207135937-1)/431833) = (1996435190482 : ℕ) := by
        rw [show (22165207135937-1)/431833 = 51328192 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  apply lucas_primality 20390349929234344504446761 (15 : ZMod 20390349929234344504446761)
  · rw [show 20390349929234344504446761-1 = 20390349929234344504446760 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 20390349929234344504446761-1 = [2^3, 5^1, 11^1, 19^1, 83^1, 1325771^1, 22165207135937^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/2) = (20390349929234344504446760 : ℕ) := by
        rw [show (20390349929234344504446761-1)/2 = 10195174964617172252223380 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/5) = (2551796742568411525876329 : ℕ) := by
        rw [show (20390349929234344504446761-1)/5 = 4078069985846868900889352 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/11) = (18520607317136907937508006 : ℕ) := by
        rw [show (20390349929234344504446761-1)/11 = 1853668175384940409495160 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/19) = (6679348691055795369595274 : ℕ) := by
        rw [show (20390349929234344504446761-1)/19 = 1073176312064965500234040 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/83) = (8782309147795049250701249 : ℕ) := by
        rw [show (20390349929234344504446761-1)/83 = 245666866617281259089720 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_1325771).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/1325771) = (6532293695440320723874304 : ℕ) := by
        rw [show (20390349929234344504446761-1)/1325771 = 15379993927483965560 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_22165207135937).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (15 : ZMod 20390349929234344504446761) ^ ((20390349929234344504446761-1)/22165207135937) = (7081846787961673294528998 : ℕ) := by
        rw [show (20390349929234344504446761-1)/22165207135937 = 919925981480 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  apply lucas_primality 3803909572078746837295094051706948091 (10 : ZMod 3803909572078746837295094051706948091)
  · rw [show 3803909572078746837295094051706948091-1 = 3803909572078746837295094051706948090 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 3803909572078746837295094051706948091-1 = [2^1, 3^1, 5^1, 23^1, 31^2, 353^1, 797^1, 20390349929234344504446761^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/2) = (3803909572078746837295094051706948090 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/2 = 1901954786039373418647547025853474045 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/3) = (3745583752606632117355051870845043237 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/3 = 1267969857359582279098364683902316030 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/5) = (3653228519550324084985149043574819229 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/5 = 760781914415749367459018810341389618 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/23) = (2675672524828646277826221981866427973 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/23 = 165387372699075949447612784856823830 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/31) = (2035186931815633027486923752644773536 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/31 = 122706760389636994751454646829256390 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/353) = (335079560218756949072620392007285377 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/353 = 10775947796257073193470521392937530 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/797) = (1949079978632304296829193129571275898 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/797 = 4772784908505328528601121771275970 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_20390349929234344504446761).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (10 : ZMod 3803909572078746837295094051706948091) ^ ((3803909572078746837295094051706948091-1)/20390349929234344504446761) = (2214184545814866539386645549970735903 : ℕ) := by
        rw [show (3803909572078746837295094051706948091-1)/20390349929234344504446761 = 186554403690 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_382709 : Nat.Prime 382709 := by
  apply lucas_primality 382709 (2 : ZMod 382709)
  · rw [show 382709-1 = 382708 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 382709-1 = [2^2, 241^1, 397^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 382709) ^ ((382709-1)/2) = (382708 : ℕ) := by
        rw [show (382709-1)/2 = 191354 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 382709) ^ ((382709-1)/241) = (305555 : ℕ) := by
        rw [show (382709-1)/241 = 1588 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (2 : ZMod 382709) ^ ((382709-1)/397) = (326471 : ℕ) := by
        rw [show (382709-1)/397 = 964 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_169046589102427 : Nat.Prime 169046589102427 := by
  apply lucas_primality 169046589102427 (5 : ZMod 169046589102427)
  · rw [show 169046589102427-1 = 169046589102426 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 169046589102427-1 = [2^1, 3^2, 7^1, 37^1, 94747^1, 382709^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/2) = (169046589102426 : ℕ) := by
        rw [show (169046589102427-1)/2 = 84523294551213 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/3) = (92319326179920 : ℕ) := by
        rw [show (169046589102427-1)/3 = 56348863034142 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/7) = (4645265193779 : ℕ) := by
        rw [show (169046589102427-1)/7 = 24149512728918 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/37) = (158547794708999 : ℕ) := by
        rw [show (169046589102427-1)/37 = 4568826732498 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/94747) = (111654791881491 : ℕ) := by
        rw [show (169046589102427-1)/94747 = 1784189358 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_382709).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (5 : ZMod 169046589102427) ^ ((169046589102427-1)/382709) = (6270827701811 : ℕ) := by
        rw [show (169046589102427-1)/382709 = 441710514 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_239369970169036633 : Nat.Prime 239369970169036633 := by
  apply lucas_primality 239369970169036633 (7 : ZMod 239369970169036633)
  · rw [show 239369970169036633-1 = 239369970169036632 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 239369970169036633-1 = [2^3, 3^1, 59^1, 169046589102427^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 239369970169036633) ^ ((239369970169036633-1)/2) = (239369970169036632 : ℕ) := by
        rw [show (239369970169036633-1)/2 = 119684985084518316 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 239369970169036633) ^ ((239369970169036633-1)/3) = (233467714928660233 : ℕ) := by
        rw [show (239369970169036633-1)/3 = 79789990056345544 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 239369970169036633) ^ ((239369970169036633-1)/59) = (228575974033335347 : ℕ) := by
        rw [show (239369970169036633-1)/59 = 4057118138458248 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_169046589102427).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (7 : ZMod 239369970169036633) ^ ((239369970169036633-1)/169046589102427) = (237022126650392966 : ℕ) := by
        rw [show (239369970169036633-1)/169046589102427 = 1416 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_1351710731785981752792617 : Nat.Prime 1351710731785981752792617 := by
  apply lucas_primality 1351710731785981752792617 (3 : ZMod 1351710731785981752792617)
  · rw [show 1351710731785981752792617-1 = 1351710731785981752792616 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 1351710731785981752792617-1 = [2^3, 19^1, 97^1, 383^1, 239369970169036633^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1351710731785981752792617) ^ ((1351710731785981752792617-1)/2) = (1351710731785981752792616 : ℕ) := by
        rw [show (1351710731785981752792617-1)/2 = 675855365892990876396308 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1351710731785981752792617) ^ ((1351710731785981752792617-1)/19) = (139004973395160181800742 : ℕ) := by
        rw [show (1351710731785981752792617-1)/19 = 71142670093999039620664 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1351710731785981752792617) ^ ((1351710731785981752792617-1)/97) = (6070949009899681967053 : ℕ) := by
        rw [show (1351710731785981752792617-1)/97 = 13935162183360636626728 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1351710731785981752792617) ^ ((1351710731785981752792617-1)/383) = (1148815366665231311579128 : ℕ) := by
        rw [show (1351710731785981752792617-1)/383 = 3529270840172276116952 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp prime_239369970169036633).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 1351710731785981752792617) ^ ((1351710731785981752792617-1)/239369970169036633) = (629516296637435428069643 : ℕ) := by
        rw [show (1351710731785981752792617-1)/239369970169036633 = 5646952 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  apply lucas_primality 4485296422913 (3 : ZMod 4485296422913)
  · rw [show 4485296422913-1 = 4485296422912 by norm_num]
    reduce_mod_char
  · intro p hp hd
    have hfac : 4485296422913-1 = [2^23, 503^1, 1063^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨t, ht, ht'⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 4485296422913) ^ ((4485296422913-1)/2) = (4485296422912 : ℕ) := by
        rw [show (4485296422913-1)/2 = 2242648211456 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 4485296422913) ^ ((4485296422913-1)/503) = (632022860276 : ℕ) := by
        rw [show (4485296422913-1)/503 = 8917090304 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow ht')
      subst p
      have hv : (3 : ZMod 4485296422913) ^ ((4485296422913-1)/1063) = (668862236023 : ℕ) := by
        rw [show (4485296422913-1)/1063 = 4219469824 by norm_num]
        push_cast
        reduce_mod_char
      rw [hv]
      apply zmod_nat_ne_one
      decide

end E1052Residual
