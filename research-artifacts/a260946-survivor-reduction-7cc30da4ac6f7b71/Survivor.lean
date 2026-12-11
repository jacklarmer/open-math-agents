import OMAReductions.R_oeis_a260946_R1

/-! A survivor-only weakening of the subgroup counting hypothesis for A260946.
The finite union argument and the reduction to primitive roots adapt OriRune's R1.
Source: https://github.com/lefttosolve2/open-math-agents/pull/166955
-/

namespace A260946.SurvivorRepair

open Finset OMA.R_oeis_a260946_R1

/-- Count large-prime failures among triangles that passed every small-prime test. -/
def SurvivorH2 : Prop := ∀ p : ℕ, p.Prime → 500<p → ¬ (p/2).Prime →
  let P := (p-1).primeFactors
  let s := P.card
  let T := ((range p) ×ˢ ((range p) ×ˢ (range p))).filter
    (fun t => 0<t.1 ∧ t.1<t.2.1 ∧ t.1^2+t.2.1^2=t.2.2^2)
  let V := fun t : ℕ × ℕ × ℕ => ((t.1*t.2.1*t.2.2 : ℕ) : ZMod p)
  let G := T.filter (fun t => ∀ q ∈ P, q≤8*s*(s+1) → V t^((p-1)/q)≠1)
  ∀ q ∈ P, 8*s*(s+1)<q → q*(G.filter (fun t => V t^((p-1)/q)=1)).card ≤ 2*T.card

/-- Any original upper bound continues to hold after restricting its numerator. -/
theorem restrict_upper {α : Type*} {T : Finset α} (good bad : α → Prop)
    [DecidablePred good] [DecidablePred bad] {q bound : ℕ}
    (h : q * (T.filter bad).card ≤ bound) :
    q * ((T.filter good).filter bad).card ≤ bound :=
  (Nat.mul_le_mul_left q (card_le_card (filter_subset_filter bad (filter_subset good T)))).trans h

theorem original_implies_filtered (h : H2) : SurvivorH2 := by
  intro p hp gt hc
  dsimp only
  intro q hq large
  exact restrict_upper _ _ (h p hp gt hc q hq large)

/-- A union bound over the small-prime survivors suffices. -/
theorem survivor_filtered {α : Type*} [DecidableEq α] (T : Finset α) (P : Finset ℕ)
    (B : ℕ → α → Prop) [∀ q, DecidablePred (B q)] (pos : T.Nonempty)
    (lower : T.card ≤ 4*(P.card+1)*(T.filter (fun t => ∀ q ∈ P, q≤8*P.card*(P.card+1) → ¬B q t)).card)
    (upper : ∀ q ∈ P, 8*P.card*(P.card+1)<q →
      q*((T.filter (fun t => ∀ r ∈ P, r≤8*P.card*(P.card+1) → ¬B r t)).filter (B q)).card
        ≤ 2*T.card) :
    ∃ t ∈ T, ∀ q ∈ P, ¬B q t := by
  classical
  let s := P.card
  let z := 8*s*(s+1)
  let G := T.filter (fun t => ∀ q ∈ P, q≤z → ¬B q t)
  let L := P.filter (fun q => z<q)
  change T.card ≤ 4*(s+1)*G.card at lower
  by_contra! none
  have cover : G ⊆ L.biUnion (fun q => G.filter (B q)) := by
    intro t ht
    obtain ⟨mem,ok⟩ := mem_filter.mp ht
    obtain ⟨q,hq,bad⟩ := none t mem
    have big : z<q := lt_of_not_ge (fun le => ok q hq le bad)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,big⟩,mem_filter.mpr ⟨ht,bad⟩⟩
  have gap : (z+1)*G.card ≤ s*(2*T.card) := calc
    _ ≤ (z+1)*(∑ q ∈ L, (G.filter (B q)).card) :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ q ∈ L, (z+1)*(G.filter (B q)).card := mul_sum ..
    _ ≤ ∑ _q ∈ L, 2*T.card := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp,big⟩ := mem_filter.mp hq
      exact (Nat.mul_le_mul_right _ big).trans (upper q hp big)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*T.card) (card_filter_le P (fun q => z<q))
  have hi : s*(2*T.card) ≤ z*G.card := calc
    _ ≤ s*(2*(4*(s+1)*G.card)) := by gcongr
    _ = _ := by dsimp [z]; ring
  have h := gap.trans hi
  have gpos : 0<G.card := by
    by_contra! hg
    have hz : G.card=0 := by omega
    rw [hz,Nat.mul_zero] at lower
    exact (card_pos.mpr pos).not_ge lower
  rw [Nat.add_mul,one_mul] at h
  omega

/-- This weakening, together with the original H1, implies Sun's exact conjecture. -/
theorem conditional_main : H1 → SurvivorH2 → type_of% @OMA.S_oeis_a260946.main := by
  classical
  intro lower upper p hp gt
  let : Fact p.Prime := ⟨hp⟩
  by_cases small : p≤500
  · let j : Fin 501 := ⟨p,by omega⟩
    obtain ⟨⟨a,b,c⟩,_,pa,ab,bc,cp,eq,tests⟩ := small_certificates j hp gt
    dsimp only [j] at pa ab bc cp eq tests
    refine ⟨a,b,c,pa,ab,cp,eq,recognize ?_ ?_⟩
    · push_cast
      exact mul_ne_zero (mul_ne_zero (cast_ne pa (by omega)) (cast_ne (by omega) (by omega)))
        (cast_ne (by omega) cp)
    · intro q hq e
      apply tests q hq
      have h := congrArg ZMod.val e
      change (((a*b*c:ℕ):ZMod p)^((p-1)/q)).val = (1 : ZMod p).val at h
      rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one] at h
      exact h
  by_cases safe : (p/2).Prime
  · obtain ⟨t,pt,lt,ok⟩ := safe_scale (by omega : 500<p) safe
    exact ⟨3*t,4*t,5*t,by omega,by omega,lt,by ring,by
      convert ok using 1
      push_cast
      ring⟩
  let T := ((range p) ×ˢ ((range p) ×ˢ (range p))).filter
    (fun t => 0<t.1 ∧ t.1<t.2.1 ∧ t.1^2+t.2.1^2=t.2.2^2)
  let B := fun q (t : ℕ × ℕ × ℕ) => ((t.1*t.2.1*t.2.2 : ℕ) : ZMod p)^((p-1)/q)=1
  have pos : T.Nonempty := ⟨(3,4,5),by simp [T]; omega⟩
  obtain ⟨⟨a,b,c⟩,ht,ok⟩ := survivor_filtered T (p-1).primeFactors B pos
    (lower p hp (by omega) safe) (upper p hp (by omega) safe)
  obtain ⟨mem,pa,ab,eq⟩ := mem_filter.mp ht
  simp only [mem_product,mem_range] at mem
  obtain ⟨ap,bp,cp⟩ := mem
  refine ⟨a,b,c,pa,ab,cp,eq,recognize ?_ ok⟩
  dsimp only at pa ab eq
  have pc : 0<c := by
    by_contra! h
    have hc : c=0 := by omega
    rw [hc] at eq
    nlinarith
  push_cast
  exact mul_ne_zero (mul_ne_zero (cast_ne pa ap) (cast_ne (by omega) bp)) (cast_ne pc cp)

end A260946.SurvivorRepair

#print axioms A260946.SurvivorRepair.survivor_filtered
#print axioms A260946.SurvivorRepair.original_implies_filtered
#print axioms A260946.SurvivorRepair.conditional_main
