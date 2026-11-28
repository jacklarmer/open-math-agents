import Characterization
import Centering

/-! # When does a minimum-size AP transversal admit reflection symmetry? -/

namespace ProgressionReflection

private theorem affine_witness {m k N s j : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hN : m*k ≤ N) (hu : N ≤ (m+1)*(k-1)) (hwidth : N+s=(m+1)*k)
    (hj : j < k) (unit : ∀ d, 0 < d → d ≤ m → Nat.Coprime d (k-j))
    (hpar : N%2=m%2) (hp : (j+1)%2=k%2) (hspan : (m-1)*j < s) :
    ∃ H : Finset ℕ, H.card=m ∧ Hits k N H ∧ (∀ z ∈ H, N+1-z ∈ H) := by
  classical
  obtain ⟨a,ha⟩ := center_offset_exists hm (by omega : s+N=(m+1)*k) hp hpar hspan
  have width_le : s ≤ k := by
    rw [Nat.add_mul, Nat.one_mul] at hwidth
    omega
  let deficit (i : Fin m) := a+i.val*j
  let x (i : Fin m) := k-a+(k-j)*i.val
  have pos (i : Fin m) : x i+deficit i=(i.val+1)*k := by
    have hs := centered_deficits hm ha i.val i.isLt
    have split : (k-j)*i.val+j*i.val=k*i.val := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj.le]
    simp only [x,deficit,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm i.val j, Nat.mul_comm i.val k]
    omega
  have inc : Monotone deficit := by
    intro i l h
    exact Nat.add_le_add_left (Nat.mul_le_mul_right j h) a
  have span (i : Fin m) : deficit i<s := (centered_deficits hm ha i.val i.isLt).1
  have residues (d : ℕ) (hd : 0 < d) (hdm : d ≤ m) (i l : Fin m) :
      x i %d=x l%d ↔ i.val%d=l.val%d := by
    change (k-a)+(k-j)*i.val ≡ (k-a)+(k-j)*l.val [MOD d] ↔ i.val ≡ l.val [MOD d]
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime (unit d hd hdm)
      (Nat.ModEq.add_left_cancel' _ h), fun h => (h.mul_left _).add_left _⟩
  have strict : StrictMono x := by
    intro i l h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by omega : 0<k-j)) _
  let H := Finset.univ.image x
  have mem (i : Fin m) : x i ∈ H := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · simp [H,Finset.card_image_of_injective _ strict.injective]
  · intro b d hb hd he
    obtain ⟨i,l,hl,hval⟩ := hit_of_deficits_and_residues hk hu hwidth x deficit
      pos inc span residues b d hb hd he
    exact ⟨l,hl,hval.symm ▸ mem i⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    let v : Fin m := ⟨m-1-i.val,by omega⟩
    have hv : deficit i+deficit v+1=s := (centered_deficits hm ha i.val i.isLt).2
    have hm' : (i.val+1)*k+(v.val+1)*k=(m+1)*k := by
      rw [← Nat.add_mul, show i.val+1+(v.val+1)=m+1 by dsimp [v]; omega]
    have pi := pos i
    have pv := pos v
    have : N+1-x i=x v := by omega
    rw [this]
    exact mem v

#print axioms affine_witness

/-- The smallest successive deficit gap supplies a feasible unit slope. -/
private theorem feasible_slope {m k N s : ℕ} (hm : 2 ≤ m)
    (hN : m*k ≤ N) (hwidth : N+s=(m+1)*k) (x defic : Fin m → ℕ)
    (pos : ∀ i, x i+defic i=(i.val+1)*k) (inc : Monotone defic)
    (width : ∀ i, defic i<s)
    (equiv : ∀ d, 0 < d → d ≤ m → ∀ i j, x i%d=x j%d ↔ i.val%d=j.val%d) :
    ∃ j, j < k ∧ (m-1)*j < s ∧ (j+1)%2=k%2 ∧
      (∀ d, 0 < d → d ≤ m → Nat.Coprime d (k-j)) := by
  classical
  let L (t : Fin (m-1)) : Fin m := ⟨t.val,by omega⟩
  let R (t : Fin (m-1)) : Fin m := ⟨t.val+1,by omega⟩
  let gap (t : Fin (m-1)) := defic (R t)-defic (L t)
  have ex : ∃ b, ∃ t : Fin (m-1), gap t=b := ⟨_,⟨0,by omega⟩,rfl⟩
  let j := Nat.find ex
  obtain ⟨p,hp⟩ := Nat.find_spec ex
  have hgap : gap p=j := hp
  have low (t : Fin (m-1)) : j ≤ gap t := Nat.find_min' ex ⟨t,rfl⟩
  have lower (t : ℕ) (ht : t<m) : t*j ≤ defic ⟨t,ht⟩ := by
    induction t with
    | zero => simp
    | succ t ih =>
      let u : Fin (m-1) := ⟨t,by omega⟩
      have before : t*j ≤ defic (L u) := ih (by omega)
      have here := low u
      have ord := inc (show L u ≤ R u from Nat.le_succ _)
      change j ≤ defic (R u)-defic (L u) at here
      change (t+1)*j ≤ defic (R u)
      rw [Nat.add_mul,Nat.one_mul]
      omega
  have span := lt_of_le_of_lt (lower (m-1) (by omega)) (width _)
  have ws : s ≤ k := by rw [Nat.add_mul,Nat.one_mul] at hwidth; omega
  have gj : j < k := by
    have hl := Nat.sub_le (defic (R p)) (defic (L p))
    change defic (R p)-defic (L p)=j at hgap
    have := width (R p)
    omega
  have diff : x (R p)=x (L p)+(k-j) := by
    have p1 := pos (L p)
    have p2 := pos (R p)
    change x (L p)+defic (L p)=(p.val+1)*k at p1
    change x (R p)+defic (R p)=(p.val+1+1)*k at p2
    rw [Nat.add_mul,Nat.one_mul] at p2
    have ord := inc (show L p ≤ R p from Nat.le_succ _)
    change defic (R p)-defic (L p)=j at hgap
    omega
  have not_eq (e : ℕ) (he : 1 < e) (hem : e ≤ m) :
      ¬(x (L p) ≡ x (R p) [MOD e]) := by
    intro heq
    have hidx := (equiv e (by omega) hem (L p) (R p)).mp heq
    have hh := Nat.ModEq.add_le_of_lt (show p.val ≡ p.val+1 [MOD e] from hidx)
      (Nat.lt_succ_self _)
    omega
  have hp2 : (j+1)%2=k%2 := by
    have hne := not_eq 2 (by decide) hm
    change x (L p)%2 ≠ x (R p)%2 at hne
    omega
  refine ⟨j,gj,span,hp2,?_⟩
  intro d hd hdm
  let e := Nat.gcd d (k-j)
  have hepos : 0<e := Nat.gcd_pos_of_pos_left _ hd
  have hle : e ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
  change e=1
  by_contra hbad
  have he := not_eq e (by omega) (by omega)
  apply he
  rw [diff]
  have h := (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right d (k-j))).symm
  simpa only [Nat.add_zero] using h.add_left (x (L p))

/-- A symmetric transversal of size m exists exactly when a transversal of
size m exists and the interval length has the same parity as m. -/
theorem symmetric_transversal_exists_iff {m k N : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hN : m*k ≤ N) (hu : N ≤ (m+1)*(k-1)) :
    (∃ H : Finset ℕ, H.card=m ∧ Hits k N H ∧ (∀ z ∈ H, N+1-z ∈ H)) ↔
      N%2=m%2 ∧ (∃ H : Finset ℕ, H.card=m ∧ Hits k N H) := by
  constructor
  · rintro ⟨H,hc,hit,hs⟩
    exact ⟨transversal_reflection_parity (by omega) hk hN hc hit hs,H,hc,hit⟩
  · rintro ⟨hpar,H,hc,hit⟩
    let s := (m+1)*k-N
    have hub := Nat.mul_le_mul_left (m+1) (Nat.sub_le k 1)
    have hw : N+s=(m+1)*k := by dsimp [s]; omega
    obtain ⟨x,defic,_,pos,inc,width,equiv⟩ :=
      (hitting_iff_deficits_and_residues (by omega) hk hN hu hw hc).mp hit
    obtain ⟨j,hj,span,hp,unit⟩ := feasible_slope hm hN hw x defic pos inc width equiv
    exact affine_witness (by omega) hk hN hu hw hj unit hpar hp span

#print axioms symmetric_transversal_exists_iff

end ProgressionReflection
