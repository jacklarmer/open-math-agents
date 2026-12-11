import Hits
import OMAReductions.R_oeis_a260946_R1

private theorem subgroup_bound (hyp : OMA.R_oeis_a260946_R1.H2)
    (p : ℕ) (hp : p.Prime) (large : 500 < p) (half : ¬ (p/2).Prime)
    (q : ℕ) (mem : q ∈ (p-1).primeFactors)
    (cutoff : 8*(p-1).primeFactors.card*((p-1).primeFactors.card+1) < q)
    (e : ℕ) (exponent : (p-1)/q = e) :
    q * (A260946.subgroupHits p e).card ≤
        2 * (A260946.triples p).card := by
  subst e
  exact hyp p hp large half q mem cutoff

attribute [local irreducible] A260946.triples A260946.subgroupHits

private theorem prime_p : Nat.Prime 12437 := by norm_num

private theorem composite_half : ¬ Nat.Prime (12437 / 2) := by norm_num

set_option maxRecDepth 50000 in
private theorem prime_factors : (12437 - 1 : ℕ).primeFactors = {2, 3109} := by decide +kernel

private theorem q_mem : 3109 ∈ (12437 - 1 : ℕ).primeFactors := by rw [prime_factors]; decide

private theorem q_large :
    8*((12437-1 : ℕ).primeFactors.card)*((12437-1 : ℕ).primeFactors.card+1) < 3109 := by
  rw [prime_factors]
  decide

private theorem incompatible (h t : ℕ) (hits : 11 ≤ h) (total : t ≤ 15958)
    (upper : 3109*h ≤ 2*t) : False := by
  omega

theorem OMA.disproof (hyp : OMA.R_oeis_a260946_R1.H2) : False :=
  incompatible _ _ A260946.eleven_hits A260946.bound_triples
    (subgroup_bound hyp 12437 prime_p (by decide) composite_half 3109 q_mem q_large 4 (by decide))

#print axioms OMA.disproof
