import Capacity462

namespace Mod462.OrderSix

private def xs : List V := [0,2,14,35,134,154,200,224]
def points : Finset V := xs.toFinset

/-- Pairs of slope and constant offset for maps x ↦ ux+s. -/
private def pairs : List (V × V) := [(1,0),(23,154),(67,0),(155,154),(221,154),(331,0)]
def symmetries : Finset (V × V) := pairs.toFinset

def next (x : V) : V := 23*x+154

private def roots (w : V) : List V := [((w.val/2 : ℕ) : V),((w.val/2+231 : ℕ) : V)]

private theorem mem_roots (u : V) : u ∈ roots (u*2) := by
  have check : ∀ k : Fin 462, k.val = k.val*2%462/2 ∨ k.val = k.val*2%462/2+231 := by
    intro k
    have := k.isLt
    omega
  have h2 : (u*2).val = u.val*2%462 := by rw [ZMod.val_mul]; rfl
  simp only [roots,List.mem_cons,h2]
  rcases check ⟨u.val,u.val_lt⟩ with h | h
  · exact Or.inl ((ZMod.natCast_zmod_val u).symm.trans (congrArg (fun n : ℕ => (n:V)) h))
  · exact Or.inr (Or.inl ((ZMod.natCast_zmod_val u).symm.trans (congrArg (fun n : ℕ => (n:V)) h)))

private def works (u s : V) : Bool := xs.all fun x => decide (u*x+s ∈ points)

private theorem works_iff (u s : V) : works u s = true ↔ ∀ x ∈ points, u*x+s ∈ points := by
  simp [works,List.all_eq_true,points]

theorem exact_stabilizer (u s : V) (unit : u.val.Coprime 462) :
    (∀ x ∈ points, u*x+s ∈ points) ↔ (u,s) ∈ symmetries := by
  have table : xs.all (fun c => xs.all (fun d => (roots (d-c)).all (fun k =>
      decide (k.val.Coprime 462 → works k c = true → (k,c) ∈ symmetries)))) = true := by decide +kernel
  have good : pairs.all (fun p => works p.1 p.2) = true := by decide +kernel
  constructor
  · intro h
    have ms : s ∈ points := by simpa using h 0 (by decide)
    have image_two := h 2 (by decide)
    have at_s := List.all_eq_true.mp table s (List.mem_toFinset.mp ms)
    have at_d := List.all_eq_true.mp at_s _ (List.mem_toFinset.mp image_two)
    have at_u := List.all_eq_true.mp at_d u (by simpa using mem_roots u)
    exact of_decide_eq_true at_u unit ((works_iff u s).mpr h)
  · intro p
    exact (works_iff u s).mp (List.all_eq_true.mp good (u,s) (List.mem_toFinset.mp p))

theorem order_six :
    (∀ x : V, next^[6] x = x) ∧ next^[2] 2 ≠ 2 ∧ next^[3] 0 ≠ 0 ∧
      symmetries.card = 6 := by decide +kernel

theorem generating_witness : points.card=8 ∧ (0:V)∈points ∧
    AddSubgroup.closure (points : Set V) = ⊤ ∧
    (∀ x∈points, ∀ y∈points, (y-x).val.gcd 154 ≠ 1) ∧ ¬ OverCapacity points := by
  have inj : ∀ a∈points, ((points.erase a).powerset.image (centeredSum a)).card =
      (points.erase a).powerset.card := by decide +kernel
  refine ⟨by decide,by decide,?_,by decide +kernel,?_⟩
  · let G := AddSubgroup.closure (points : Set V)
    have two : (2:V)∈G := AddSubgroup.subset_closure (show (2:V)∈points by decide)
    have n : (35:V)∈G := AddSubgroup.subset_closure (show (35:V)∈points by decide)
    have one : (1:V) ∈ G := by
      have h := G.sub_mem n (G.nsmul_mem two 17)
      rwa [show (35:V)-17•(2:V)=1 by decide] at h
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro overflow
    obtain ⟨a,ha,S,hs,T,ht,neq,eq⟩ := collision_of_overCapacity overflow
    exact neq ((Finset.card_image_iff.mp (inj a ha)) (Finset.mem_powerset.mpr hs)
      (Finset.mem_powerset.mpr ht) eq)

end Mod462.OrderSix

#print axioms Mod462.OrderSix.exact_stabilizer
#print axioms Mod462.OrderSix.order_six
#print axioms Mod462.OrderSix.generating_witness
