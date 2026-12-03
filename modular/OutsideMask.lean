import OutsideModel
import FastClass
import CliqueSoundFacts

namespace Mod330.OutsideModel

/-- The outsider scan uses precisely the capacity mask of the full-row search.
Only the first coordinate of each row enters the residue-class counts. -/
theorem cap_eq_capMask (xs : List ℕ) (b : ℕ) :
    cap xs b = Fast.capMask (xs.map fun n => (n, 0)) b := by
  simp only [cap, Fast.capMask, List.filter_map, List.length_map, Function.comp_def] <;> rfl

/-- No point of the completion outside the current prefix has its bit set
in the updated capacity mask. -/
theorem cap_fresh {A : Finset V} {xs : List ℕ} {x : V} (hBad : Bad A)
    (heven : (A.filter fun y => y.val % 2 = 0).card ≤ 4)
    (hn : (xs.map (fun n : ℕ => (n : V))).Nodup) (bounds : ∀ n ∈ xs, n < 330)
    (hsub : CliqueSound.points xs ⊆ A) (hx : x ∈ A) (hf : x ∉ CliqueSound.points xs)
    (b : ℕ) : (cap xs b).testBit x.val = false := by
  rw [cap_eq_capMask]
  refine Fast.capMask_fresh hBad heven ?_ ?_ hx ?_ b
  · simpa only [List.map_map, Function.comp_def] using hn
  · intro r hr
    obtain ⟨n, hmem, rfl⟩ := List.mem_map.mp hr
    exact ⟨bounds n hmem, hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hmem, rfl⟩))⟩
  · simpa only [CliqueSound.points, List.map_map, Function.comp_def] using hf

theorem mask_lt {xs : List ℕ} (h : ∀ n ∈ xs, n < 330) : mask xs < 2^330 := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons n ns ih =>
    apply Nat.or_lt_two_pow
    · simpa only [Nat.shiftLeft_eq, one_mul] using
        Nat.pow_lt_pow_right (by decide : 1 < 2) (h n List.mem_cons_self)
    · exact ih (fun _ hn => h _ (List.mem_cons_of_mem _ hn))

theorem mask_bit {xs : List ℕ} {n : ℕ} (hn : n ∈ xs) : (mask xs).testBit n = true := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    rcases List.mem_cons.mp hn with rfl | h
    · simp [mask, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · simp [mask, Nat.testBit_or, ih h]

end Mod330.OutsideModel

#print axioms Mod330.OutsideModel.cap_eq_capMask
#print axioms Mod330.OutsideModel.cap_fresh
#print axioms Mod330.OutsideModel.mask_lt
#print axioms Mod330.OutsideModel.mask_bit
