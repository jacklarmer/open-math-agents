import Mathlib

/-! Prescribed finite words and an infinite family for the canonical Erdős 261 orbit.
The take-prefix estimate follows the reduction in PR #230757. The three earlier
certificates and their accepted comparisons are in PRs #230757 and #231782. -/

namespace OrbitSTS

def q (j : ℕ) : ℕ := 11 + 10*j

def v : ℕ → ℕ
  | 0 => 5957
  | j+1 => 1024*v j + 837

def n (j : ℕ) : ℕ := v j - q j - 1

theorem parameters (j : ℕ) :
    q j + 2 ≤ v j ∧ Odd (v j) ∧ 8*(2^(q j)*4) = 11*v j+9 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hlarge, _, hbal⟩ := ih
    have hq : q (j+1) = q j+10 := by simp [q, Nat.mul_add, Nat.add_assoc]
    rw [hq, pow_add]
    change q j + 10 + 2 ≤ 1024*v j+837 ∧ Odd (1024*v j+837) ∧
      8*(2^(q j)*2^10*4) = 11*(1024*v j+837)+9
    refine ⟨by omega, ⟨512*v j+418, by omega⟩, ?_⟩
    norm_num
    omega

theorem start (j : ℕ) :
    0 < n j ∧ Odd (n j) ∧ n j + 1 + q j = v j := by
  obtain ⟨hlarge,⟨h,hh⟩,_⟩ := parameters j
  have hq : q j = 11 + 10*j := rfl
  unfold n
  refine ⟨by omega, ⟨h-(5*j+6), by omega⟩, by omega⟩

theorem strictMono_n : StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := (parameters j).1
  have hq : q (j+1) = q j+10 := by simp [q, Nat.mul_add, Nat.add_assoc]
  simp only [n, v, hq]
  omega

theorem lower_bound (j : ℕ) : 5945 ≤ n j :=
  strictMono_n.monotone (Nat.zero_le j)

theorem start_residue (j : ℕ) : n j % 4 = if j % 2 = 0 then 1 else 3 := by
  have hv : v j % 4 = 1 := by cases j <;> simp [v, Nat.add_mod, Nat.mul_mod]
  have hs := (start j).2.2
  unfold q at hs
  split <;> omega

/-- The take-prefix gap estimate follows the earlier project's take-run lemma (PR 230757). -/
theorem take_prefix (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    (t k r g : ℕ) (hg : 0 < g) (hgap : r+g = 2*k+2) (hbound : 2^t*g < 2*(k+t)) :
    (step^[t] (k,r)).1 = k+t ∧ (step^[t] (k,r)).2 + 2^t*g = 2*(k+t)+2 := by
  induction t generalizing k r g with
  | zero => exact ⟨rfl, by simpa using hgap⟩
  | succ t ih =>
    have lower (s : ℕ) : 2*g+2*s ≤ 2^(s+1)*g := by
      induction s with
      | zero => simp
      | succ s hs =>
        rw [pow_succ, Nat.mul_right_comm] 
        omega
    have ht : k+1 < r := by have := lower t; omega
    have hscale : 2^t * (2*g) = 2^(t+1)*g := by rw [pow_succ]; ring
    have hn : step (k,r) = (k+1,2*(r-k)) := by rw [hstep,if_pos ht]
    obtain ⟨hk,hr⟩ := ih (k+1) (2*(r-k)) (2*g) (by omega) (by omega)
      (by rw [hscale]; omega)
    rw [Function.iterate_succ_apply, hn]
    rw [hscale] at hr
    exact ⟨by omega, by omega⟩

/-- After the initial take run, three steps (skip, take, skip) reach the diagonal. -/
theorem hit_of_balance (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {n q : ℕ} (hv : 9 < n+1+q) (hb : 8*(2^q*4) = 11*(n+1+q)+9) :
    (step^[q+3] (n+1,2*n)).2 = n+1+(q+3) := by
  let v := n+1+q
  let G := 2^q*4
  change 9 < v at hv
  change 8*G = 11*v+9 at hb
  obtain ⟨hk, hr⟩ := take_prefix step hstep q (n+1) (2*n) 4 (by decide) (by omega)
    (show G < 2*v by omega)
  let r := (step^[q] (n+1,2*n)).2
  change r+G = 2*v+2 at hr
  have h0 : step^[q] (n+1,2*n) = (v,r) := Prod.ext hk rfl
  have h1 : step (v,r) = (v+1,2*r) := by rw [hstep, if_neg (by omega)]
  have h2 : step (v+1,2*r) = (v+2,2*(2*r-(v+1))) := by rw [hstep, if_pos (by omega)]
  have h3 : step (v+2,2*(2*r-(v+1))) = (v+3, 2*(2*(2*r-(v+1)))) := by
    rw [hstep, if_neg (by omega)]
  rw [show q+3 = 3+q by omega, Function.iterate_add_apply step 3 q, h0,
    show n+1+(3+q) = v+3 by dsimp only [v]; omega]
  change (step (step (step (v,r)))).2 = v+3
  rw [h1,h2,h3]
  dsimp
  omega

theorem family_hits (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r)) (j : ℕ) :
    ∃ s : ℕ, (step^[2*s+2] (n j+1,2*n j)).2 = n j+1+(2*s+2) := by
  have hstart := (start j).2.2
  have hbal := (parameters j).2.2
  rw [← hstart] at hbal
  have hq : q j = 11 + 10*j := rfl
  have hh := hit_of_balance step hstep (n := n j) (q := q j) (by omega) hbal
  refine ⟨6+5*j, ?_⟩
  rwa [show 2*(6+5*j)+2 = q j+3 by omega]

end OrbitSTS

namespace OrbitSTSExclusions

private theorem beyond {n q t : ℕ} (ht : q < t) (h : n+1+q < 2^q*4) :
    2*(n+t) < 2^t*4 := by
  induction t, ht using Nat.le_induction with
  | base => rw [pow_succ]; omega
  | succ t hqt ih => rw [pow_succ]; omega

private theorem unique_crossing {n q t : ℕ}
    (hqa : n+1+q < 2^q*4) (hqb : 2^q*4 ≤ 2*(n+q))
    (hta : n+1+t < 2^t*4) (htb : 2^t*4 ≤ 2*(n+t)) : t=q := by
  rcases lt_trichotomy t q with lt | eq | gt
  · exact False.elim ((not_lt_of_ge hqb) (beyond lt hta))
  · exact eq
  · exact False.elim ((not_lt_of_ge htb) (beyond gt hqa))

private theorem exp_lower (e : ℕ) (he : 0 < e) : 2*e+2 ≤ 2^(e+1) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih => rw [pow_succ _ (e+1)]; omega

/-- All starts in the two-skip STS family are outside the zero-skip, one-skip and
STTSTT families in the accepted earlier reductions. -/
theorem excludes {n q : ℕ} (hn : 21 ≤ n) (hbal : 8*(2^q*4) = 11*(n+1+q)+9) :
    (¬ ∃ t : ℕ, 0<t ∧ 2^t*4=n+1+t+2) ∧
    (¬ ∃ t e : ℕ, 0<t ∧ 0<e ∧
      let v:=n+1+t
      let b:=v+e+1
      let s:=2^(e+1)
      s≤b+2 ∧ (2^t*4)*s=b+2+s*v) ∧
    (¬ ∃ t : ℕ, 64*(2^t*4)=73*(n+1+t)+32) := by
  have hqa : n+1+q < 2^q*4 := by omega
  have hqb : 2^q*4 ≤ 2*(n+q) := by omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t, -, eq⟩
    have := unique_crossing hqa hqb (t:=t) (by omega) (by omega)
    subst t
    omega
  · rintro ⟨t,e,-,he,_,eq⟩
    let s := 2^(e+1)
    let v := n+1+t
    let g := 2^t*4
    change g*s = v+e+1+2+s*v at eq
    have hs : 2*e+2 ≤ s := exp_lower e he
    have hv : 22 ≤ v := by dsimp only [v]; omega
    have hta : v < g := by
      by_contra! h
      have := Nat.mul_le_mul_right s h
      nlinarith
    have htb : g ≤ 2*(n+t) := by
      by_contra! h
      have hvn : n+t+1=v := by dsimp only [v]; omega
      have hgs : (2*(n+t)+1)*s ≤ g*s := Nat.mul_le_mul_right s h
      have hvs : (v-1)*(2*e+2) ≤ (v-1)*s := Nat.mul_le_mul_left _ hs
      have hpre : v-1+1=v := by omega
      have hlarge : 0 ≤ (v-2) * e := Nat.zero_le _
      have hpre' : v-2+2=v := by omega
      nlinarith [Nat.mul_le_mul_right e (show 2 ≤ v by omega)]
    have hit := unique_crossing hqa hqb (t:=t) hta htb
    have hmain : 8*g = 11*v+9 := by simpa only [g,v,hit] using hbal
    have hscaled : 3*s*(v+3) = 8*(v+e+3) := by
      linear_combination (norm := ring_nf) 8*eq - s*hmain
    have hs' : 8+e ≤ 3*s := by omega
    have hh := Nat.mul_le_mul_right (v+3) hs'
    have heprod := Nat.mul_le_mul_right e hv
    nlinarith
  · rintro ⟨t,eq⟩
    have := unique_crossing hqa hqb (t:=t) (by omega) (by omega)
    subst t
    omega

end OrbitSTSExclusions

namespace OrbitSTS

/-- Infinitely many starts excluded by the three previous certificates still hit. -/
theorem infinitely_many_new_starts : Set.Infinite
    {m : ℕ | 21 ≤ m ∧ Odd m ∧
       (¬ ∃ t : ℕ, 0<t ∧ 2^t*4=m+1+t+2) ∧
       (¬ ∃ t e : ℕ, 0<t ∧ 0<e ∧
         let v:=m+1+t
         let b:=v+e+1
         let s:=2^(e+1)
         s≤b+2 ∧ (2^t*4)*s=b+2+s*v) ∧
       (¬ ∃ t : ℕ, 64*(2^t*4)=73*(m+1+t)+32) ∧
       let step := fun p : ℕ × ℕ => (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
       ∃ s : ℕ, (step^[2*s+2] (m+1,2*m)).2 = m+1+(2*s+2)} := by
  apply (Set.infinite_range_of_injective strictMono_n.injective).mono
  rintro _ ⟨j,rfl⟩
  have low : 21 ≤ n j := le_trans (by decide : 21 ≤ 5945) (lower_bound j)
  have hbal := (parameters j).2.2
  rw [← (start j).2.2] at hbal
  obtain ⟨h0,h1,h2⟩ := OrbitSTSExclusions.excludes low hbal
  exact ⟨low,(start j).2.1,h0,h1,h2,family_hits _ (fun _ _ => rfl) j⟩

end OrbitSTS

namespace OrbitMask

/-- From level `k` and scaled residual `r`, the canonical orbit takes `k`
precisely if the residual exceeds `k+1`. -/
def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)

/-- The dyadic weight of a prescribed word starting at level `k`. `true`
means skip. The terminal level is always taken to finish the representation. -/
def weight : List Bool → ℕ → ℕ
  | [], k => k
  | b :: w, k => weight w (k+1) + if b then 0 else 2^(w.length+1)*k

theorem weight_bounds (w : List Bool) (k : ℕ) :
    k+w.length ≤ weight w k ∧ weight w k < 2^w.length*(2*k+2) := by
  induction w generalizing k with
  | nil => simp [weight]; omega
  | cons b w ih =>
    obtain ⟨hlo,hhi⟩ := ih (k+1)
    simp only [List.length_cons, weight]
    have he : 2^(w.length+1)*(2*k+2) =
        2^w.length*(2*(k+1)+2)+2^(w.length+1)*k := by rw [pow_succ]; ring
    rw [he]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega

/-- Balance for a prescribed mask certifies that the deterministic orbit
reaches its terminal level. The single size condition forces all its takes:
even the smallest possible nonempty suffix weighs more than one at a take.
The maximal finite suffix is strictly lighter than the infinite all-take tail. -/
theorem hit (w : List Bool) (k r : ℕ)
    (hsize : 2^w.length < k+w.length) (hbalance : 2^w.length*r = weight w k) :
    step^[w.length] (k,r) = (k+w.length,k+w.length) := by
  induction w generalizing k r with
  | nil => simpa [weight] using hbalance
  | cons b w ih =>
    let d := 2^w.length
    have hd : 0 < d := pow_pos (by decide) _
    have hpow : 2^(w.length+1) = 2*d := by dsimp [d]; rw [pow_succ]; omega
    change 2^(w.length+1) < k+(w.length+1) at hsize
    rw [hpow] at hsize
    have hs : 2^w.length < k+1+w.length := by change d < _; omega
    obtain ⟨hlo,hhi⟩ := weight_bounds w (k+1)
    change weight w (k+1) < d*(2*(k+1)+2) at hhi
    simp only [List.length_cons, weight, hpow] at hbalance
    rw [List.length_cons, Function.iterate_succ_apply]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbalance
      have ht : k+1 < r := by
        by_contra! bad
        have hm := Nat.mul_le_mul_left (2*d) bad
        have eqn : 2*d*(k+1) = 2*d*k+2*d := by ring
        rw [eqn] at hm
        omega
      have hb : 2^w.length*(2*(r-k)) = weight w (k+1) := by
        change d*(2*(r-k)) = _
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show k ≤ r by omega)
        rw [ha] at hbalance ⊢
        simp only [Nat.add_sub_cancel_left]
        nlinarith only [hbalance]
      rw [show step (k,r) = (k+1,2*(r-k)) by simp [step,ht], ih _ _ hs hb]
      congr 1 <;> omega
    | true =>
      simp only [↓reduceIte, add_zero] at hbalance
      have hskip : ¬ k+1 < r := by
        intro bad
        have hm := Nat.mul_le_mul_left (2*d) (show k+2 ≤ r by omega)
        have eqn : 2*d*(k+2) = d*(2*(k+1)+2) := by ring
        omega
      have hb : 2^w.length*(2*r) = weight w (k+1) := by
        change d*(2*r) = _
        rw [← hbalance]; ring
      rw [show step (k,r) = (k+1,2*r) by simp [step,hskip], ih _ _ hs hb]
      congr 1 <;> omega

/-- The terminal gap and the weighted contribution from every prescribed skip. -/
def gapWeight : List Bool → ℕ → ℕ
  | [], k => k+2
  | b :: w, k => gapWeight w (k+1) + if b then 2^(w.length+1)*k else 0

theorem weight_add_gapWeight (w : List Bool) (k : ℕ) :
    weight w k + gapWeight w k = 2^w.length*(2*k+2) := by
  induction w generalizing k with
  | nil => simp [weight, gapWeight]; omega
  | cons b w ih =>
    have h := ih (k+1)
    have he : 2^(w.length+1)*(2*k+2) =
        2^w.length*(2*(k+1)+2)+2^(w.length+1)*k := by rw [pow_succ]; ring
    cases b <;> simp only [weight, gapWeight, List.length_cons, Bool.false_eq_true,
      ↓reduceIte, add_zero, he] <;> omega

/-- A single linear balance for the proposed skips and the initial gap
implies the actual orbit hits its terminal level. -/
theorem hit_of_gap (w : List Bool) (k r g : ℕ) (hgap : r+g = 2*k+2)
    (hsize : 2^w.length < k+w.length) (hbalance : 2^w.length*g = gapWeight w k) :
    step^[w.length] (k,r) = (k+w.length,k+w.length) := by
  apply hit w k r hsize
  have he := congrArg (fun x : ℕ => 2^w.length*x) hgap
  simp only [Nat.mul_add] at he
  have sum := weight_add_gapWeight w k
  rw [Nat.mul_add] at sum
  omega

end OrbitMask

namespace OrbitMask

/-- A proposed finite mask after `q` initial takes. The single power-size
condition guarantees both the initial run and every prescribed suffix branch. -/
theorem hit_start (w : List Bool) (n q : ℕ)
    (hsize : 2^(w.length+1) < (n+1+q)+w.length)
    (hbalance : 2^w.length*(2^q*4) = gapWeight w (n+1+q)) :
    step^[q+w.length] (n+1,2*n) = (n+1+(q+w.length), n+1+(q+w.length)) := by
  let v := n+1+q
  let g := 2^q*4
  let d := 2^w.length
  have hs : 2*d < v+w.length := by simpa only [v,d,pow_succ,Nat.mul_comm 2] using hsize
  change d*g = gapWeight w v at hbalance
  have prefixBound : g < 2*v := by
    by_contra! bad
    have hb := Nat.mul_le_mul_left d bad
    have sum := weight_add_gapWeight w v
    change _ = d*(2*v+2) at sum
    have hlo := (weight_bounds w v).1
    rw [Nat.mul_add] at sum
    omega
  obtain ⟨hk,hr⟩ := OrbitSTS.take_prefix step (fun _ _ => rfl) q (n+1) (2*n) 4
    (by decide) (by omega) prefixBound
  let r := (step^[q] (n+1,2*n)).2
  have hp : step^[q] (n+1,2*n) = (v,r) := Prod.ext hk rfl
  have hm := hit_of_gap w v r g hr (by change d < _; omega) hbalance
  rw [Nat.add_comm q w.length, Function.iterate_add_apply, hp, hm]
  dsimp only [v]
  congr 1 <;> omega

end OrbitMask

namespace OrbitMask

/-- A prescribed word with the positive even hitting time in the conjecture. -/
def Covered (n : ℕ) : Prop := ∃ (q : ℕ) (w : List Bool) (j : ℕ),
  q+w.length = 2*j+2 ∧ 2^(w.length+1) < n+1+q+w.length ∧
  2^w.length*(2^q*4) = gapWeight w (n+1+q)

theorem covered_hits {n : ℕ} (h : Covered n) :
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2) := by
  rcases h with ⟨q,w,j,ht,hs,hb⟩
  refine ⟨j, ?_⟩
  rw [← ht, hit_start w n q hs hb]

theorem sts_covered (j : ℕ) : Covered (OrbitSTS.n j) := by
  refine ⟨OrbitSTS.q j,[true,false,true],6+5*j,?_,?_,?_⟩
  · simp [OrbitSTS.q]
    omega
  · have := OrbitSTS.lower_bound j
    simp
    omega
  · have hb := (OrbitSTS.parameters j).2.2
    rw [← (OrbitSTS.start j).2.2] at hb
    simp [gapWeight]
    omega

end OrbitMask

