import OutsideScan

namespace Mod330.OutsideSectors

def tailOf (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else tailOf x ys

theorem tailOf_split (before : List Nat) (x : Nat) (after : List Nat)
    (hn : (before ++ x :: after).Nodup) :
    tailOf x (before ++ x :: after) = after := by
  induction before with
  | nil => simp [tailOf]
  | cons y ys ih =>
    have h := List.nodup_cons.mp hn
    have hy : y ≠ x := by
      intro he
      exact h.1 (by simp [he])
    simpa [tailOf,hy] using ih h.2

theorem scan_zero (visit : Nat → List Nat → Nat) (xs : List Nat)
    (hz : ∀ pre x post, xs = pre ++ x :: post → visit x post = 0) :
    SuffixScan.scan visit xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h₁ := hz [] x xs rfl
    have h₂ := ih (fun p b q h => hz (x::p) b q (congrArg (x :: ·) h))
    simp [SuffixScan.scan,h₁,h₂]

/-- The closed computation assigned to an ordered pair of initial outsiders.
Tail lookup is only used on duplicate-free input lists. -/
def sector (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ)
    (outside inside : List Nat) (x y : Nat) : Nat :=
  let t := advance s x
  let xs := trim t x (tailOf x outside)
  let inner := trim t x inside
  let u := advance t y
  OutsideScan.count advance trim finish k u (trim u y (tailOf y xs)) (trim u y inner)

theorem zero_of_sectors (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ) (outside inside : List Nat)
    (hn : outside.Nodup)
    (htrim : ∀ t x (xs : List Nat), xs.Nodup → (trim t x xs).Nodup)
    (hsector : ∀ x ∈ outside, ∀ y ∈ trim (advance s x) x (tailOf x outside),
        sector advance trim finish k s outside inside x y = 0) :
    OutsideScan.count advance trim finish (k+2) s outside inside = 0 := by
  rw [OutsideScan.count]
  apply scan_zero
  intro pre x post he
  have hx : x ∈ outside := by simp [he]
  have hsplit : tailOf x outside = post := by
    subst outside
    exact tailOf_split pre x post hn
  have hp : post.Nodup := by
    subst outside
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  dsimp only
  split
  next =>
    rw [OutsideScan.count]
    apply scan_zero
    intro p y q hy
    have hmem : y ∈ trim (advance s x) x (tailOf x outside) := by
      rw [hsplit,hy]
      simp
    have ht : tailOf y (trim (advance s x) x post) = q := by
      have hd := htrim (advance s x) x post hp
      rw [hy] at hd ⊢
      exact tailOf_split p y q hd
    dsimp only
    split
    next =>
      have hv := hsector x hx y hmem
      simpa only [sector,hsplit,ht] using hv
    next => rfl
  next => rfl

/-- The first two branch indices can be computed without invoking the finish
function. They are the complete domain of the independently certified sectors. -/
def domain (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (s : σ) (outside : List Nat) : List (Nat × Nat) :=
  outside.flatMap fun x =>
    (trim (advance s x) x (tailOf x outside)).map fun y => (x,y)

theorem zero_of_domain (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) (k : Nat) (s : σ) (outside inside : List Nat)
    (hn : outside.Nodup)
    (htrim : ∀ t x (xs : List Nat), xs.Nodup → (trim t x xs).Nodup)
    (hdom : ∀ p ∈ domain advance trim s outside,
      sector advance trim finish k s outside inside p.1 p.2 = 0) :
    OutsideScan.count advance trim finish (k+2) s outside inside = 0 := by
  apply zero_of_sectors _ _ _ _ _ _ _ hn htrim
  intro x hx y hy
  apply hdom (x,y)
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

#print axioms zero_of_sectors
#print axioms zero_of_domain

end Mod330.OutsideSectors
