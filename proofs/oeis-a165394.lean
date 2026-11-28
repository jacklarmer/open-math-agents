import OMAStatements.S_oeis_a165394

namespace OMA.S_oeis_a165394

/-! # Both conjectures for OEIS A165394

`FourColorStrip.barker_conjectures` proves the quartic and the ordinary generating
function for all corner-anchored, side-connected four-colour strips. The original
problem and attribution are recorded at https://oeis.org/A165394 .
The final theorem counts physical boards using `StripGeometry.Walk`.
-/

namespace StripGeometry

def HasColor (c : Nat) (v : Col) : Prop := v.1 = c ∨ v.2 = c

def Cross (c : Nat) (l r : Col) : Prop :=
  (l.1 = c ∧ r.1 = c) ∨ (l.2 = c ∧ r.2 = c)

def Cuts (cols : List Col) : Prop :=
  ∀ (L R : List Col) (l r : Col), cols = L ++ l :: r :: R →
    ∀ c : Nat, c ≠ 0 → (∃ v ∈ L ++ [l], HasColor c v) →
      (∃ v ∈ r :: R, HasColor c v) → Cross c l r

def ScanWith {σ : Type} (step : σ → Nat → Nat → Option σ) (s : σ) : List Col → Prop
  | [] => True
  | v :: vs => ∃ t, step s v.1 v.2 = some t ∧ ScanWith step t vs

end StripGeometry

/-! # The quartic formula for OEIS A165394

Scan the slanted two-row array one physical column at a time. Zero represents
the missing cell in a boundary column. Each color meeting the frontier has a
single component there, since two cells of the same color in the current
column are adjacent. A closed color can never return. A color straddling a
cut must have an edge across it in at least one row. -/

namespace SlantedArray

structure State where
  top : Nat
  bottom : Nat
  closed : List Nat
deriving DecidableEq, Repr

def step (s : State) (a b : Nat) : Option State :=
  let old := [s.top, s.bottom]
  let new := [a, b]
  let connected := old.all fun t =>
    t == 0 || !new.contains t || (s.top == t && a == t) || (s.bottom == t && b == t)
  let fresh := !s.closed.contains a && !s.closed.contains b
  if connected && fresh then
    some ⟨a, b, s.closed ++ old.filter (fun t => t != 0 && !new.contains t)⟩
  else none

def initial : List State :=
  colors.filterMap fun a => step ⟨1, 0, []⟩ a 3

def children (s : State) : List State :=
  colors.flatMap fun a => colors.filterMap fun b =>
    if a == s.top && b == s.bottom then none else step s a b

def finish (s : State) : Nat :=
  if s.top == 2 && (step s 0 4).isSome then 1 else 0

/-- Number of possible completions with k additional full columns. -/
def ways : Nat → State → Nat
  | 0, s => finish s
  | k+1, s => ways k s + ((children s).map (ways k)).sum

def aggregate (l : List State) (k : Nat) : Nat := (l.map (ways k)).sum

def frontiers : Nat → List State
  | 0 => initial
  | j+1 => (frontiers j).flatMap children

def layer (j k : Nat) : Nat := aggregate (frontiers j) k

/-- The n by 2 strip, for n ≥ 2, has n−1 full columns. The compulsory first
full column is already present in `initial`. -/
def arrayCount (n : Nat) : Nat :=
  if n < 2 then 0 else layer 0 (n-2)

theorem aggregate_succ (l : List State) (k : Nat) :
    aggregate l (k+1) = aggregate l k + aggregate (l.flatMap children) k := by
  induction l with
  | nil => simp [aggregate]
  | cons s l ih =>
    simp only [aggregate, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, ways] at ih ⊢
    omega

theorem layer_succ (j k : Nat) :
    layer j (k+1) = layer j k + layer (j+1) k :=
  aggregate_succ _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem seeds :
    layer 0 0 = 1 ∧ layer 1 0 = 8 ∧ layer 2 0 = 20 ∧ layer 3 0 = 20 ∧
    layer 4 0 = 8 ∧ layer 5 0 = 0 ∧ frontiers 6 = [] := by decide

theorem six (k : Nat) : layer 6 k = 0 := by
  simp [layer, seeds.2.2.2.2.2.2, aggregate]

theorem layers (k : Nat) :
    3 * layer 0 k = k^4 + 4*k^3 + 11*k^2 + 8*k + 3 ∧
    3 * layer 1 k = 4*k^3 + 18*k^2 + 38*k + 24 ∧
    3 * layer 2 k = 12*k^2 + 48*k + 60 ∧
    3 * layer 3 k = 24*k + 60 ∧
    3 * layer 4 k = 24 ∧ 3 * layer 5 k = 0 := by
  induction k with
  | zero =>
    obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := seeds
    simp [h0, h1, h2, h3, h4, h5]
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    simp only [layer_succ, Nat.reduceAdd, six, Nat.mul_add, h0, h1, h2, h3, h4, h5,
      Nat.add_zero]
    repeat' apply And.intro
    all_goals first | exact True.intro | ring

/-- Barker's formula, with negative terms moved to the other side and the
denominator cleared. -/
theorem barker (n : Nat) (hn : 2 ≤ n) :
    3 * arrayCount n + 20*n + 4*n^3 = 15 + 11*n^2 + n^4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : arrayCount (2+k) = layer 0 k := by simp [arrayCount, Nat.add_comm]
  rw [he, (layers k).1]
  ring

end SlantedArray

namespace StripGeometry

abbrev Scan := ScanWith SlantedArray.step

end StripGeometry

namespace StripCount
open SlantedArray

theorem step_valid {s t : State} {a b : Nat} (_ha : a ∈ colors) (_hb : b ∈ colors)
    (hh : step s a b = some t) :
    t.top = a ∧ t.bottom = b ∧ t.top ∉ t.closed ∧ t.bottom ∉ t.closed := by
  simp only [step] at hh
  split at hh
  next h =>
    cases hh
    simp at h
    simpa [List.mem_filter] using h.2
  next => contradiction

private theorem step_self (s : State) (ht : s.top ∉ s.closed) (hb : s.bottom ∉ s.closed) :
    step s s.top s.bottom = some s := by
  cases s with
  | mk a b closed =>
    simp only at ht hb
    simp [step, ht, hb]

private def other (s : State) (p : Nat × Nat) : Option State :=
  if p.1 == s.top && p.2 == s.bottom then none else step s p.1 p.2

private theorem children_eq (s : State) :
    alphabet.filterMap (other s) = children s := by
  simp [alphabet, children, other, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]

private theorem split_weights (xs : List (Nat × Nat)) (s : State) (f : State → Nat)
    (ht : s.top ∉ s.closed) (hb : s.bottom ∉ s.closed) :
    (xs.map (fun p => ((step s p.1 p.2).map f).getD 0)).sum =
    xs.count (s.top,s.bottom) * f s + ((xs.filterMap (other s)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases he : x = (s.top, s.bottom)
    · subst x
      simp [other, step_self s ht hb, ih, Nat.add_mul, Nat.add_comm, Nat.add_assoc]
    · have hh : (x.1 == s.top && x.2 == s.bottom) = false := by
        simpa [Bool.and_eq_false_iff, not_and_or] using
          (show ¬ (x.1 = s.top ∧ x.2 = s.bottom) from fun h => he (Prod.ext h.1 h.2))
      cases hs : step s x.1 x.2 <;>
        simp [other, hh, hs, he, ih, Nat.add_left_comm]

theorem move_sum (s : State) (ht : s.top ∈ colors) (hb : s.bottom ∈ colors)
    (hct : s.top ∉ s.closed) (hcb : s.bottom ∉ s.closed) (f : State → Nat) :
    (alphabet.map (fun p => ((step s p.1 p.2).map f).getD 0)).sum =
    f s + ((children s).map f).sum := by
  have hone : alphabet.count (s.top,s.bottom) = 1 := by
    simp [colors] at ht hb
    rcases ht with h|h|h|h <;> rcases hb with g|g|g|g <;> rw [h,g] <;> decide
  simpa [hone, children_eq] using split_weights alphabet s f hct hcb

end StripCount

namespace StripCount

open StripGeometry SlantedArray

theorem fullWords_nodup (k : Nat) : (fullWords k).Nodup := by
  induction k with
  | zero => simp [fullWords]
  | succ k ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    have ha : alphabet.Nodup := by decide
    apply ha.imp
    intro p q hpq w hp hq
    rcases List.mem_map.mp hp with ⟨xs, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨ys, _, h⟩
    exact hpq (List.cons.inj h).1.symm

theorem mem_fullWords_iff {k : Nat} {w : List Col} :
    w ∈ fullWords k ↔ w.length = k ∧ ∀ p ∈ w, p ∈ alphabet := by
  induction k generalizing w with
  | zero => cases w <;> simp [fullWords]
  | succ k ih =>
    cases w with
    | nil => simp [fullWords]
    | cons x xs => simp [fullWords, ih, and_comm, and_left_comm]

theorem filterCount_congr {α : Type} (ws : List α) {P Q : α → Prop}
    (h : ∀ w, P w ↔ Q w) : filterCount ws P = filterCount ws Q := by
  have he : P = Q := funext (fun w => propext (h w))
  rw [he]

theorem filterCount_false {α : Type} (ws : List α) :
    filterCount ws (fun _ => False) = 0 := by
  classical
  simp [filterCount]

theorem count_flatMap {α β : Type} (ls : List α) (f : α → List β) (P : β → Prop) :
    filterCount (ls.flatMap f) P = (ls.map (fun x => filterCount (f x) P)).sum := by
  induction ls with
  | nil => simp [filterCount]
  | cons a as ih =>
    simpa [filterCount, List.length_append, List.filter_append] using ih

theorem count_map {α β : Type} (ls : List α) (f : α → β) (P : β → Prop) :
    filterCount (ls.map f) P = filterCount ls (fun a => P (f a)) := by
  classical
  simp [filterCount, List.filter_map, Function.comp_def]

private theorem count_succ (k : Nat) (P : List Col → Prop) :
    filterCount (fullWords (k+1)) P =
    (alphabet.map (fun p => filterCount (fullWords k) (fun xs => P (p :: xs)))).sum := by
  simp only [fullWords, count_flatMap, count_map]

def EndOK (s : State) (xs : List Col) : Prop :=
  lastTop s.top xs = 2 ∧ Scan s (xs ++ [(0,4)])

private theorem count_end (s : State) (k : Nat) (ht : s.top ∈ colors)
    (hb : s.bottom ∈ colors) (hct : s.top ∉ s.closed) (hcb : s.bottom ∉ s.closed) :
    filterCount (fullWords k) (EndOK s) = ways k s := by
  classical
  induction k generalizing s with
  | zero =>
    cases hh : step s 0 4 <;> by_cases hh2 : s.top = 2 <;>
      simp [fullWords, filterCount, EndOK, lastTop, Scan, ScanWith, ways, finish, hh, hh2]
  | succ k ih =>
    rw [count_succ, ways, ← move_sum s ht hb hct hcb (ways k)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hp' : p.1 ∈ colors ∧ p.2 ∈ colors := by
      obtain ⟨a, ha, e⟩ := List.mem_flatMap.mp hp
      obtain ⟨b, hb', h⟩ := List.mem_map.mp e
      subst p
      exact ⟨ha, hb'⟩
    cases hh : step s p.1 p.2 with
    | none =>
      rw [show (none : Option State).map (ways k) = none by rfl]
      change _ = 0
      refine Eq.trans ?_ (filterCount_false (fullWords k))
      apply filterCount_congr
      intro xs
      simp [EndOK, Scan, ScanWith, hh]
    | some t =>
      obtain ⟨ha, hb', hc, hd⟩ := step_valid hp'.1 hp'.2 hh
      change _ = ways k t
      rw [← ih t (by simpa only [ha] using hp'.1) (by simpa only [hb'] using hp'.2) hc hd]
      apply filterCount_congr
      intro xs
      simp [EndOK, lastTop, Scan, ScanWith, hh, ha]

theorem physicalCount_congr (n : Nat) {P Q : List Col → Prop}
    (h : ∀ w, P w ↔ Q w) : physicalCount n P = physicalCount n Q := by
  have he : P = Q := funext (fun w => propext (h w))
  rw [he]

theorem physicalCount_congr_from_start (n : Nat) {P Q : List Col → Prop}
    (h : ∀ xs, P ((1,0) :: xs) ↔ Q ((1,0) :: xs)) :
    physicalCount n P = physicalCount n Q := by
  unfold physicalCount
  split
  · rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply filterCount_congr
    intro xs
    exact and_congr_right' (h _)

private theorem sum_option {α β : Type} (xs : List α) (f : α → Option β) (v : β → Nat) :
    (xs.map (fun a => ((f a).map v).getD 0)).sum = ((xs.filterMap f).map v).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : f a <;> simp [e, ih]

theorem physicalCount_scan (n : Nat) :
    physicalCount n (fun w => Scan ⟨1,0,[]⟩ w.tail) = arrayCount n := by
  classical
  by_cases hn : n < 2
  · simp [physicalCount, arrayCount, hn]
  simp only [physicalCount, arrayCount, hn, if_false, layer, aggregate, frontiers, initial]
  rw [← sum_option]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  cases h : step ⟨1,0,[]⟩ a 3 with
  | none =>
    change _ = 0
    refine Eq.trans ?_ (filterCount_false (fullWords (n-2)))
    apply filterCount_congr
    intro xs
    simp [Scan, ScanWith, h]
  | some s =>
    obtain ⟨ht,hb,hct,hcb⟩ := step_valid ha (by decide : 3 ∈ colors) h
    change _ = ways (n-2) s
    rw [← count_end s (n-2) (by simpa only [ht] using ha) (by simp [hb, colors]) hct hcb]
    apply filterCount_congr
    intro xs
    simp [Scan, ScanWith, EndOK, ht, h]

end StripCount

namespace StripGeometry

def IndexCuts (xs : List Col) : Prop :=
  ∀ c : Nat, c ≠ 0 → ∀ i j k : Nat, i ≤ k → k < j →
    (∃ v, xs[i]? = some v ∧ HasColor c v) →
    (∃ v, xs[j]? = some v ∧ HasColor c v) →
    ∃ u v, xs[k]? = some u ∧ xs[k+1]? = some v ∧ Cross c u v

end StripGeometry

namespace StripGeometry

/-- Every occupied pair must be joined across each intervening cut. A cut may
be specified either by splitting the word or by the index of its left column. -/
theorem indexCuts_iff_cuts (xs : List Col) : IndexCuts xs ↔ Cuts xs := by
  constructor
  · intro h L R l r he c hc ha hb
    subst xs
    obtain ⟨a, ha, hac⟩ := ha
    obtain ⟨b, hb, hbc⟩ := hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
    have hlen := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [List.length_append, List.length_singleton] at hlen
    have hword : L ++ l :: r :: R = (L ++ [l]) ++ r :: R := by simp
    have hu : (L ++ l :: r :: R)[i]? = some a := by
      rw [hword, List.getElem?_append_left]
      · exact hi
      · simpa using hlen
    have hv : (L ++ l :: r :: R)[L.length + 1 + j]? = some b := by
      rw [hword, List.getElem?_append_right]
      · simpa using hj
      · simp
    obtain ⟨u,v,hu',hv',hcross⟩ := h c hc i (L.length + 1 + j) L.length
      (by omega) (by omega) ⟨a,hu,hac⟩ ⟨b,hv,hbc⟩
    rw [List.getElem?_append_right (Nat.le_refl _)] at hu'
    rw [List.getElem?_append_right (Nat.le_succ _)] at hv'
    simp at hu' hv'
    simpa [← hu', ← hv'] using hcross
  · intro h c hc i j k hik hkj ⟨a,hia,hca⟩ ⟨b,hjb,hcb⟩
    have hjlen := (List.getElem?_eq_some_iff.mp hjb).choose
    have hkl : k < xs.length := by omega
    have hk1 : k+1 < xs.length := by omega
    have hcut : xs = xs.take k ++ xs[k] :: xs[k+1] :: xs.drop (k+2) := by
      rw [← List.drop_eq_getElem_cons hk1, ← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    refine ⟨xs[k], xs[k+1], by simp [hkl], by simp [hk1], ?_⟩
    apply h _ _ _ _ hcut c hc
    · refine ⟨a, ?_, hca⟩
      rw [← List.take_succ_eq_append_getElem hkl, List.mem_iff_getElem?]
      exact ⟨i, by simpa [List.getElem?_take_of_lt (show i < k + 1 by omega)] using hia⟩
    · refine ⟨b, ?_, hcb⟩
      rw [← List.drop_eq_getElem_cons hk1, List.mem_iff_getElem?]
      refine ⟨j-(k+1), ?_⟩
      rwa [List.getElem?_drop, show k+1+(j-(k+1)) = j by omega]

end StripGeometry

namespace StripGeometry

/-- Any side-neighbor walk from the left to the right of a cut traverses an
edge of its own color across that cut. -/
theorem walk_crosses_cut {xs : List Col} {c : Nat} {p q : Cell}
    (w : Walk xs c p q) (k : Nat) (hl : p.1 ≤ k) (hr : k < q.1) :
    ∃ u v, xs[k]? = some u ∧ xs[k+1]? = some v ∧ Cross c u v := by
  induction w with
  | stay _ => omega
  | @hop p q hp hq ht =>
    rcases ht with he | ⟨he | he, hs⟩
    · omega
    · have hpk : p.1 = k := by omega
      have hqk : q.1 = k+1 := by omega
      obtain ⟨u, hu, huc⟩ := hp
      obtain ⟨v, hv, hvc⟩ := hq
      refine ⟨u, v, hpk ▸ hu, hqk ▸ hv, ?_⟩
      rw [← hs] at hvc
      cases hb : p.2 with
      | false => exact Or.inl ⟨by simpa [hb] using huc, by simpa [hb] using hvc⟩
      | true => exact Or.inr ⟨by simpa [hb] using huc, by simpa [hb] using hvc⟩
    · omega
  | @join p m q _ _ ihl ihr =>
    by_cases hm : m.1 ≤ k
    · exact ihr hm hr
    · exact ihl hl (by omega)

private theorem exists_colored_cell {xs : List Col} {c i : Nat}
    (h : ∃ v, xs[i]? = some v ∧ HasColor c v) :
    ∃ r : Bool, AtColor xs c (i, r) := by
  obtain ⟨v, hv, ht | hb⟩ := h
  · exact ⟨false, v, hv, ht⟩
  · exact ⟨true, v, hv, hb⟩

theorem connected_indexCuts {xs : List Col} (h : ConnectedColors xs) : IndexCuts xs := by
  intro c hc i j k hi hj hp hq
  obtain ⟨ri, hri⟩ := exists_colored_cell hp
  obtain ⟨rj, hrj⟩ := exists_colored_cell hq
  exact walk_crosses_cut (h c hc (i,ri) (j,rj) hri hrj) k hi hj

end StripGeometry

namespace StripGeometry

private theorem walk_reverse {xs : List Col} {c : Nat} {p q : Cell}
    (w : Walk xs c p q) : Walk xs c q p := by
  induction w with
  | stay hp => exact .stay hp
  | hop hp hq ht =>
    apply Walk.hop hq hp
    rcases ht with h | ⟨h,hr⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, hr.symm⟩
  | join _ _ h₁ h₂ => exact .join h₂ h₁

private theorem occurs_of_cell {xs : List Col} {c i : Nat} {s : Bool}
    (hp : AtColor xs c (i,s)) : ∃ v, xs[i]? = some v ∧ HasColor c v := by
  obtain ⟨v,hv,hc⟩ := hp
  refine ⟨v,hv,?_⟩
  cases s with
  | false => exact Or.inl hc
  | true => exact Or.inr hc

private theorem common_row {xs : List Col} {c k : Nat}
    (h : ∃ u v, xs[k]? = some u ∧ xs[k+1]? = some v ∧ Cross c u v) :
    ∃ b : Bool, AtColor xs c (k,b) ∧ AtColor xs c (k+1,b) := by
  obtain ⟨u,v,hu,hv,hc⟩ := h
  rcases hc with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨false, ⟨u,hu,a⟩, ⟨v,hv,b⟩⟩
  · exact ⟨true, ⟨u,hu,a⟩, ⟨v,hv,b⟩⟩

private theorem walk_right {xs : List Col} {c i : Nat} {b : Bool}
    (h : IndexCuts xs) (hc : c ≠ 0) (hs : AtColor xs c (i,b)) :
    ∀ (d : Nat) (s : Bool), AtColor xs c (i+d,s) → Walk xs c (i,b) (i+d,s) := by
  intro d
  induction d with
  | zero =>
    intro s he
    exact .hop hs he (Or.inl rfl)
  | succ d ih =>
    intro s he
    have hk := h c hc i (i+d.succ) (i+d) (by omega) (by omega)
      (occurs_of_cell hs) (occurs_of_cell he)
    obtain ⟨r,hl,hr⟩ := common_row hk
    exact .join (ih r hl) (.join (.hop hl hr (Or.inr ⟨Or.inl rfl,rfl⟩))
      (.hop hr he (Or.inl rfl)))

theorem indexCuts_connected {xs : List Col} (h : IndexCuts xs) : ConnectedColors xs := by
  intro c hc p q hp hq
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  rcases Nat.le_total i j with hij | hji
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact walk_right h hc hp d t hq
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hji
    exact walk_reverse (walk_right h hc hq d s hp)

end StripGeometry

namespace StripGeometry

/-- Global reachability by sides of cells of each color is equivalent to
requiring a same-color horizontal edge at every cut that separates two
occurrences of that color. Zero denotes a missing cell at the boundaries. -/
theorem connected_iff_cuts (xs : List Col) : ConnectedColors xs ↔ Cuts xs :=
  ⟨fun h => (indexCuts_iff_cuts xs).mp (connected_indexCuts h),
   fun h => indexCuts_connected ((indexCuts_iff_cuts xs).mpr h)⟩

end StripGeometry

namespace StripGeometry

open SlantedArray

def current (s : State) : Col := (s.top, s.bottom)

def nextState (s : State) (v : Col) : State :=
  ⟨v.1, v.2, s.closed ++ [s.top, s.bottom].filter
    (fun c => c != 0 && !([v.1, v.2].contains c))⟩

def Permitted (s : State) (v : Col) : Prop :=
  (∀ c, c ≠ 0 → HasColor c (current s) → HasColor c v → Cross c (current s) v) ∧
  (∀ c ∈ s.closed, ¬ HasColor c v)

theorem nextState_mem {s : State} {v : Col} {c : Nat} :
    c ∈ (nextState s v).closed ↔
    c ∈ s.closed ∨ (HasColor c (current s) ∧ c ≠ 0 ∧ ¬ HasColor c v) := by
  simp only [nextState, List.mem_append, List.mem_filter, Bool.and_eq_true,
    bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff,
    List.mem_cons, List.not_mem_nil, or_false, current, HasColor]
  grind

theorem step_iff {s t : State} {v : Col} :
    step s v.1 v.2 = some t ↔ Permitted s v ∧ t = nextState s v := by
  let f (c : Nat) := c == 0 || !([v.1, v.2].contains c) ||
    (s.top == c && v.1 == c) || (s.bottom == c && v.2 == c)
  have absent (c : Nat) : (!([v.1,v.2].contains c)) = true ↔ ¬ HasColor c v := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    rw [List.contains_iff_mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, HasColor]
    grind
  have check : [s.top,s.bottom].all f = true ↔
      ∀ c, c ≠ 0 → HasColor c (current s) → HasColor c v → Cross c (current s) v := by
    rw [List.all_eq_true]
    simp only [List.mem_cons, List.not_mem_nil, or_false, f, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, absent]
    unfold HasColor current Cross
    dsimp
    constructor <;> intro h c <;> specialize h c <;> grind
  have fresh : ((!s.closed.contains v.1) && (!s.closed.contains v.2)) = true ↔
      ∀ c ∈ s.closed, ¬ HasColor c v := by
    simp [HasColor]
    grind
  change (if [s.top,s.bottom].all f && ((!s.closed.contains v.1) && (!s.closed.contains v.2)) then
      some (nextState s v) else none) = some t ↔ _
  split_ifs with h
  · rw [Bool.and_eq_true, check, fresh] at h
    constructor
    · intro hs
      exact ⟨h, (Option.some.inj hs).symm⟩
    · intro hs
      exact congrArg some hs.2.symm
  · rw [Bool.and_eq_true, check, fresh] at h
    constructor
    · intro hs
      cases hs
    · intro hs
      exact (h hs.1).elim

end StripGeometry

namespace StripGeometry

theorem cuts_singleton (x : Col) : Cuts [x] := by
  intro L R l r h
  have he := congrArg List.length h
  simp at he
  omega

theorem cuts_cons_cons (x y : Col) (ys : List Col) :
    Cuts (x :: y :: ys) ↔
      Cuts (y :: ys) ∧
      ∀ c, c ≠ 0 → HasColor c x → (∃ v ∈ y :: ys, HasColor c v) → Cross c x y := by
  constructor
  · intro hall
    constructor
    · intro L R l r he c hc hleft hright
      apply hall (x :: L) R l r (congrArg (List.cons x) he) c hc _ hright
      obtain ⟨v, hv, hvc⟩ := hleft
      exact ⟨v, List.mem_cons_of_mem x hv, hvc⟩
    · intro c hc hx hright
      exact hall [] ys x y rfl c hc ⟨x, by simp, hx⟩ hright
  · rintro ⟨ht, hf⟩ L R l r he c hc hleft hright
    cases L with
    | nil =>
      change x :: y :: ys = l :: r :: R at he
      injection he with hl htail
      injection htail with hr hR
      subst l
      subst r
      subst R
      apply hf c hc _ hright
      simpa using hleft
    | cons z L =>
      change x :: y :: ys = z :: (L ++ l :: r :: R) at he
      injection he with hx htail
      subst z
      apply ht L R l r htail c hc _ hright
      obtain ⟨v, hv, hvc⟩ := hleft
      change v ∈ x :: (L ++ [l]) at hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst v
        obtain ⟨w, hw, hwc⟩ := hright
        have hw' : w ∈ y :: ys := by
          rw [htail]
          exact List.mem_append_right L (List.mem_cons_of_mem l hw)
        have crossed := hf c hc hvc ⟨w, hw', hwc⟩
        have hyc : HasColor c y := crossed.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
        refine ⟨y, ?_, hyc⟩
        cases L with
        | nil => exact List.mem_singleton.mpr (List.cons.inj htail).1
        | cons a L => exact List.mem_cons.mpr (Or.inl (List.cons.inj htail).1)
      · exact ⟨v, hv, hvc⟩

end StripGeometry

namespace StripGeometry

open SlantedArray

private def Avoids (closed : List Nat) (xs : List Col) : Prop :=
  ∀ c ∈ closed, ∀ x ∈ xs, ¬ HasColor c x

private theorem scan_general (xs : List Col) (s : State) :
    Scan s xs ↔ Cuts (current s :: xs) ∧ Avoids s.closed xs := by
  induction xs generalizing s with
  | nil =>
    simp [Scan, ScanWith, cuts_singleton, Avoids]
  | cons v xs ih =>
    change (∃ t, step s v.1 v.2 = some t ∧ Scan t xs) ↔ _
    have step_scan : (∃ t, step s v.1 v.2 = some t ∧ Scan t xs) ↔
        Permitted s v ∧ Scan (nextState s v) xs := by
      constructor
      · rintro ⟨t, h, rest⟩
        obtain ⟨p, rfl⟩ := step_iff.mp h
        exact ⟨p, rest⟩
      · rintro ⟨p, rest⟩
        exact ⟨_, step_iff.mpr ⟨p, rfl⟩, rest⟩
    rw [step_scan, ih, cuts_cons_cons]
    change (Permitted s v ∧ Cuts (v :: xs) ∧ Avoids (nextState s v).closed xs) ↔ _
    constructor
    · rintro ⟨⟨hcross, hfresh⟩, htail, hsafe⟩
      refine ⟨⟨htail, ?_⟩, ?_⟩
      · intro c hc hprev hsome
        by_cases hnow : HasColor c v
        · exact hcross c hc hprev hnow
        · obtain ⟨w, hw, hwc⟩ := hsome
          rcases List.mem_cons.mp hw with rfl | hw
          · exact (hnow hwc).elim
          · exact (hsafe c (nextState_mem.mpr (Or.inr ⟨hprev,hc,hnow⟩)) w hw hwc).elim
      · intro c hc w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hfresh c hc
        · exact hsafe c (nextState_mem.mpr (Or.inl hc)) w hw
    · rintro ⟨⟨htail, hcut⟩, hsafe⟩
      refine ⟨⟨?_, ?_⟩, htail, ?_⟩
      · intro c hc hp hv
        exact hcut c hc hp ⟨v, List.mem_cons_self, hv⟩
      · intro c hc
        exact hsafe c hc v List.mem_cons_self
      · intro c hc w hw hwc
        rcases nextState_mem.mp hc with hc | ⟨hp, hn, hv⟩
        · exact hsafe c hc w (List.mem_cons_of_mem v hw) hwc
        · rcases hcut c hn hp ⟨w, List.mem_cons_of_mem v hw, hwc⟩ with h | h
          · exact hv (Or.inl h.2)
          · exact hv (Or.inr h.2)

theorem scan_iff_cuts (first : Col) (xs : List Col) :
    Scan ⟨first.1, first.2, []⟩ xs ↔ Cuts (first :: xs) := by
  simpa [Avoids, current] using (scan_general xs ⟨first.1, first.2, []⟩)

end StripGeometry

/-! The coefficient identity for the rational generating function of A165394. -/

namespace SlantedArray

def shifted (n d : Nat) : Int :=
  if d ≤ n then (arrayCount (n-d) : Int) else 0

def denominatorProductCoeff (n : Nat) : Int :=
  shifted n 0 - 5*shifted n 1 + 10*shifted n 2 -
    10*shifted n 3 + 5*shifted n 4 - shifted n 5

def numeratorCoeff (n : Nat) : Int :=
  match n with
  | 2 => 1
  | 3 => 4
  | 4 => 2
  | 6 => 1
  | _ => 0

private theorem quartic_int (n : Nat) (hn : 2 ≤ n) :
    3 * (arrayCount n : Int) + 20*n + 4*(n:Int)^3 = 15+11*(n:Int)^2+(n:Int)^4 := by
  exact_mod_cast barker n hn

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem generating_function_certificate (n : Nat) :
    denominatorProductCoeff n = numeratorCoeff n := by
  by_cases hn : n < 7
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
    have h0 := quartic_int (7+k) (by omega)
    have h1 := quartic_int (6+k) (by omega)
    have h2 := quartic_int (5+k) (by omega)
    have h3 := quartic_int (4+k) (by omega)
    have h4 := quartic_int (3+k) (by omega)
    have h5 := quartic_int (2+k) (by omega)
    have he : numeratorCoeff (7+k) = 0 := by rw [Nat.add_comm]; rfl
    rw [he]
    unfold denominatorProductCoeff shifted
    simp only [show 0 ≤ 7+k by omega, show 1 ≤ 7+k by omega, show 2 ≤ 7+k by omega,
      show 3 ≤ 7+k by omega, show 4 ≤ 7+k by omega, show 5 ≤ 7+k by omega, if_true,
      Nat.sub_zero, show 7+k-1 = 6+k by omega, show 7+k-2 = 5+k by omega,
      show 7+k-3 = 4+k by omega, show 7+k-4 = 3+k by omega, show 7+k-5 = 2+k by omega]
    push_cast at h0 h1 h2 h3 h4 h5
    nlinarith only [h0, h1, h2, h3, h4, h5]

end SlantedArray

namespace SlantedArray
open PowerSeries

/-- The ordinary generating function, as a formal power-series identity over the integers. -/
theorem generating_series :
    (PowerSeries.mk (fun n => (arrayCount n : ℤ))) * (1 - X)^5 =
      X^2 * (1 + X) * (1 + 3*X - X^2 + X^3) := by
  let F := PowerSeries.mk (fun n => (arrayCount n : ℤ))
  change F * (1 - X)^5 = _
  have expand : F * (1 - X)^5 =
      F * X^0 - (5 : ℕ) • (F * X^1) + (10 : ℕ) • (F * X^2) -
      (10 : ℕ) • (F * X^3) + (5 : ℕ) • (F * X^4) - F * X^5 := by
    simp only [nsmul_eq_mul]
    ring
  have numer : (X : PowerSeries ℤ)^2 * (1 + X) * (1 + 3*X - X^2 + X^3) =
      X^2 + (4 : ℕ) • X^3 + (2 : ℕ) • X^4 + X^6 := by
    simp only [nsmul_eq_mul]
    ring
  rw [expand, numer]
  ext n
  have hshift (d : ℕ) : coeff n (F * X^d) = shifted n d := by
    simp only [F, shifted, coeff_mul_X_pow', coeff_mk]
  simp only [map_sub, map_add, map_nsmul]
  simp only [hshift, nsmul_eq_mul, Nat.cast_ofNat]
  change denominatorProductCoeff n = _
  rw [generating_function_certificate]
  simp only [coeff_X_pow]
  by_cases h : n < 7
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
    have hzero : numeratorCoeff (7+k) = 0 := by rw [Nat.add_comm]; rfl
    simp [hzero, show 7+k ≠ 2 by omega, show 7+k ≠ 3 by omega,
      show 7+k ≠ 4 by omega, show 7+k ≠ 6 by omega]

end SlantedArray

namespace FourColorStrip

open PowerSeries

private theorem geometric_count (n : Nat) : boardCount n = SlantedArray.arrayCount n := by
  calc
    boardCount n = StripCount.physicalCount n (fun w => StripGeometry.Scan ⟨1,0,[]⟩ w.tail) := by
      apply StripCount.physicalCount_congr_from_start
      intro xs
      exact (StripGeometry.connected_iff_cuts ((1,0) :: xs)).trans
        (StripGeometry.scan_iff_cuts (1,0) xs).symm
    _ = SlantedArray.arrayCount n := StripCount.physicalCount_scan n

/-- The quartic and ordinary generating function conjectured for OEIS A165394. -/
theorem barker_conjectures :
    (∀ n : ℕ, 2 ≤ n → 3 * boardCount n + 20*n + 4*n^3 = 15 + 11*n^2 + n^4) ∧
    (PowerSeries.mk (fun n => (boardCount n : ℤ))) * (1 - X)^5 =
      X^2 * (1 + X) * (1 + 3*X - X^2 + X^3) := by
  simp only [geometric_count]
  exact ⟨SlantedArray.barker, SlantedArray.generating_series⟩

end FourColorStrip

end OMA.S_oeis_a165394

theorem OMA.solution : type_of% @OMA.S_oeis_a165394.main :=
  OMA.S_oeis_a165394.FourColorStrip.barker_conjectures
