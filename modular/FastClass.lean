import Fast
import Pruning

namespace Mod330.Fast

set_option exponentiation.threshold 512

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem unshifted_bits :
    ∀ d : Fin 331, 0 < d.val → d.val ∣ 330 → ∀ x : Fin 330,
    (full / (2^d.val - 1)).testBit x.val = decide (x.val % d.val = 0) := by decide

theorem classMask_testBit {d r x : ℕ} (hd : 0 < d) (hdvd : d ∣ 330) (hr : r < d)
    (hx : x < 330) : (classMask d r).testBit x = decide (x % d = r) := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 330) hdvd
  rw [classMask, Nat.testBit_shiftLeft]
  by_cases hxr : r ≤ x
  · simp only [decide_eq_true hxr, Bool.true_and]
    rw [unshifted_bits ⟨d, by omega⟩ hd hdvd ⟨x-r,by omega⟩]
    congr 1
    apply propext
    constructor
    · intro h
      have he := congrArg (fun n : ℕ => n % d) (Nat.sub_add_cancel hxr)
      simpa only [Nat.add_mod, h, Nat.mod_eq_of_lt hr, Nat.zero_add] using he.symm
    · intro h
      have he := Nat.mod_add_div x d
      rw [h] at he
      change (x-r) % d = 0
      rw [show x-r = d*(x/d) by omega]
      simp
  · have hxd : x < d := by omega
    simp [hxr, Nat.mod_eq_of_lt hxd, show x ≠ r by omega]

private theorem valid_fast_cap (p : ℕ × ℕ) (hp : p ∈ residueCaps) :
    0 < p.1 ∧ p.1 ∣ 330 ∧ p.1 * ((330 / p.1) / 2 ^ p.2) < 2 ^ (8 - p.2) := by
  simp only [residueCaps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

theorem bad_fast_residue_bound {A : Finset V} (hA : Bad A)
    (p : ℕ × ℕ) (hp : p ∈ residueCaps) (r : ℕ) :
    (A.filter (fun x => x.val % p.1 = r)).card ≤ p.2 := by
  by_contra! hcount
  obtain ⟨hd, hv, hnum⟩ := valid_fast_cap p hp
  exact hA.2.2.2.2 (violation_collision
    (Mod330Capacity.prefix_overflow_330 A A p.1 r p.2 hA.1 (by rfl) hd hv hcount hnum))

/-- The accumulated saturation masks never exclude an unused point of a
normalized counterexample, for any row used to update the masks. -/
theorem capMask_fresh {A : Finset V} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    {rows : List Engine.Row} (hn : (rows.map (fun r => (r.1 : V))).Nodup)
    (hmem : ∀ r ∈ rows, r.1 < 330 ∧ (r.1 : V) ∈ A)
    {x : V} (hx : x ∈ A) (hfresh : x ∉ (rows.map (fun r => (r.1 : V))).toFinset)
    (b : ℕ) : (capMask rows b).testBit x.val = false := by
  let count (d : ℕ) := (rows.filter fun r => r.1 % d == b % d).length
  have low (d : ℕ) : x.val % d = b % d →
      count d < (A.filter (fun z => z.val % d = b % d)).card := by
    intro he
    exact Mod330.row_count_lt_of_fresh (P := fun n => n % d = b % d) rows A hn hmem hx hfresh he
  let ini := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  have hi : ini.testBit x.val = false := by
    dsimp only [ini]
    split
    · rename_i h
      have hh : b%2 = 0 ∧ 4 ≤ count 2 := by simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h
      rw [classMask_testBit (by decide) (by decide) (by decide) x.val_lt]
      by_cases he : x.val % 2 = 0
      · have hl := low 2 (he.trans hh.1.symm)
        rw [hh.1] at hl
        omega
      · simp [he]
    · simp
  let step := fun (ban : ℕ) (p : ℕ × ℕ) =>
    if p.2 ≤ count p.1 then ban ||| classMask p.1 (b % p.1) else ban
  have hs (ban : ℕ) (hb : ban.testBit x.val = false) (p) (hp : p ∈ residueCaps) :
      (step ban p).testBit x.val = false := by
    dsimp only [step]
    split
    · rename_i hc
      obtain ⟨hd,hdiv,_⟩ := valid_fast_cap p hp
      have hne : x.val % p.1 ≠ b % p.1 := by
        intro he
        exact (Nat.not_lt_of_ge hc) ((low _ he).trans_le (bad_fast_residue_bound hA p hp _))
      simp only [Nat.testBit_or, hb, Bool.false_or,
        classMask_testBit hd hdiv (Nat.mod_lt _ hd) x.val_lt, decide_eq_false hne]
    · exact hb
  exact List.foldlRecOn (motive := fun ban => ban.testBit x.val = false)
    residueCaps step (b := ini) hi hs

#print axioms classMask_testBit
#print axioms capMask_fresh
end Mod330.Fast
