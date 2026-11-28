import Mathlib

/-! The top-down argument in S. W. Graham, *Unitary perfect numbers with
squarefree odd part* (1989), orders the odd prime divisors by size. Here is
the resulting injectivity statement for arbitrary odd squarefree supports. -/

namespace E1052Completion

def num (S : Finset ℕ) : ℕ := ∏ q ∈ S, (1 + q)
def den (S : Finset ℕ) : ℕ := ∏ q ∈ S, q
def good (S : Finset ℕ) : Prop := ∀ q ∈ S, q.Prime ∧ 2 < q

private theorem not_dvd_next {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hle : q ≤ p) : ¬p ∣ 1 + q := by
  rintro ⟨d, hd⟩
  have hlt : d < 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    omega
  have hpos : 0 < d := by
    by_contra! hn
    have : d = 0 := by omega
    simp [this] at hd
  have heq : d = 1 := by omega
  rcases hp.odd_of_ne_two (by omega) with ⟨x, hx⟩
  rcases hq.odd_of_ne_two (by omega) with ⟨y, hy⟩
  simp [heq] at hd
  omega

private theorem max_contradiction {S T : Finset ℕ} {p : ℕ}
    (hs : good S) (ht : good T) (hp : p ∈ S) (hn : p ∉ T)
    (hm : ∀ q ∈ S, q ≤ p) (he : num S * den T = num T * den S) : False := by
  obtain ⟨hp', hp2⟩ := hs p hp
  have hpden : p ∣ den S := Finset.dvd_prod_of_mem (fun x : ℕ => x) hp
  have hdiv : p ∣ num S * den T := he ▸ dvd_mul_of_dvd_right hpden _
  rcases hp'.dvd_mul.mp hdiv with hd | hd
  · obtain ⟨q, hq, hqd⟩ := (hp'.prime.dvd_finsetProd_iff (fun x : ℕ => 1 + x)).mp hd
    exact not_dvd_next hp' (hs q hq).1 hp2 (hs q hq).2 (hm q hq) hqd
  · obtain ⟨q, hq, hqd⟩ := (hp'.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp' (ht q hq).1).mp hqd
    exact hn (heq ▸ hq)

theorem odd_support_unique {S T : Finset ℕ} (hs : good S) (ht : good T)
    (h : num S * den T = num T * den S) : S = T := by
  classical
  let C := S ∩ T
  let A := S \ T
  let B := T \ S
  have hsn : num C * num A = num S := Finset.prod_inter_mul_prod_sdiff S T _
  have hsd : den C * den A = den S := Finset.prod_inter_mul_prod_sdiff S T _
  have htn : num C * num B = num T := by
    simpa only [C, B, num, Finset.inter_comm S T] using Finset.prod_inter_mul_prod_sdiff T S (fun q : ℕ => 1+q)
  have htd : den C * den B = den T := by
    simpa only [C, B, den, Finset.inter_comm S T] using Finset.prod_inter_mul_prod_sdiff T S (fun q : ℕ => q)
  have hcp : 0 < num C * den C := Nat.mul_pos
    (Finset.prod_pos (fun i _ => by omega))
    (Finset.prod_pos (fun i hi => (hs i (Finset.mem_inter.mp hi).1).1.pos))
  have hab : num A * den B = num B * den A := by
    apply Nat.eq_of_mul_eq_mul_left hcp
    calc
      _ = (num C * num A) * (den C * den B) := by ring
      _ = (num C * num B) * (den C * den A) := by simpa only [hsn, hsd, htn, htd] using h
      _ = _ := by ring
  have ha : good A := fun q hq => hs q (Finset.mem_sdiff.mp hq).1
  have hb : good B := fun q hq => ht q (Finset.mem_sdiff.mp hq).1
  by_contra hne
  have hu : (A ∪ B).Nonempty := by
    by_contra! hempty
    have hinc : S ⊆ T ∧ T ⊆ S := by simpa [A, B] using hempty
    exact hne (Finset.Subset.antisymm hinc.1 hinc.2)
  let p := (A ∪ B).max' hu
  have hp := (A ∪ B).max'_mem hu
  have hm : ∀ q ∈ A ∪ B, q ≤ p := fun _ hq => Finset.le_max' _ _ hq
  rcases Finset.mem_union.mp hp with hpA | hpB
  · apply max_contradiction ha hb hpA _ (fun q hq => hm q (Finset.mem_union_left _ hq)) hab
    exact fun hf => (Finset.mem_sdiff.mp hpA).2 (Finset.mem_sdiff.mp hf).1
  · apply max_contradiction hb ha hpB _ (fun q hq => hm q (Finset.mem_union_right _ hq)) hab.symm
    exact fun hf => (Finset.mem_sdiff.mp hpB).2 (Finset.mem_sdiff.mp hf).1

theorem fixed_core_unique {u b : ℕ} (hu : 0 < u) {S T : Finset ℕ}
    (hs : good S) (ht : good T)
    (hS : u * num S = (2*b) * den S) (hT : u * num T = (2*b) * den T) :
    S = T := by
  apply odd_support_unique hs ht
  apply Nat.eq_of_mul_eq_mul_left hu
  calc
    _ = (u * num S) * den T := by ring
    _ = (u * num T) * den S := by rw [hS, hT]; ring
    _ = _ := by ring

end E1052Completion

#print axioms E1052Completion.fixed_core_unique
