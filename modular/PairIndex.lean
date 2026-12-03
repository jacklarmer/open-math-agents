import PairView

namespace Mod330.PairIndex
open OutsideModel OutsideSectors PairView

private theorem trim_nodup (s x) {xs : List Nat} (hn : xs.Nodup) : (trim s x xs).Nodup :=
  hn.filter _

private theorem tail_nodup (x) {xs : List Nat} (hn : xs.Nodup) : (tailOf x xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a ss ih =>
    rw [tailOf]
    split
    next => exact (List.nodup_cons.mp hn).2
    next => exact ih (List.nodup_cons.mp hn).2

private theorem outer_nodup : outs.Nodup := by
  exact (trim_nodup _ _ (trim_nodup _ _ List.nodup_range)).filter _

theorem pair_nodup (x y : Nat) : (atPair x y).2.1.Nodup := by
  exact trim_nodup _ _ (tail_nodup _ (trim_nodup _ _ (tail_nodup _ outer_nodup)))

def nth (x y i : Nat) : Nat := ((atPair x y).2.1[i]?).getD 0

/-- Enumerating a literal bounded finite index avoids placing all per-quintet
numbers in the submitted source. Only actual list indices must be checked. -/
theorem close (x y n : Nat) (hlen : (atPair x y).2.1.length = n)
    (checks : ∀ i : Fin n, leaf (atPair x y) (nth x y i.val) = 0) :
    sector advance trim finish 1 start outs ins x y = 0 := by
  rw [sector_eq]
  apply clear_of_leaves _ (pair_nodup x y)
  intro z hz
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
  have found := checks ⟨i,hlen ▸ hi⟩
  simpa only [nth, List.getElem?_eq_getElem hi, Option.getD_some, he] using found

def Below (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | k+1 => P k ∧ Below P k

theorem get_below {P : Nat → Prop} {n : Nat} (h : Below P n) :
    ∀ i : Fin n, P i.val := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro i
    by_cases hi : i.val = k
    · rw [hi]
      exact h.1
    · exact ih h.2 ⟨i.val,by omega⟩

theorem close_below (n x y : Nat) (hlen : (atPair x y).2.1.length = n)
    (checks : Below (fun i => leaf (atPair x y) (nth x y i) = 0) n) :
    sector advance trim finish 1 start outs ins x y = 0 :=
  close x y n hlen (get_below checks)

#print axioms close
#print axioms close_below

end Mod330.PairIndex
