import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Binary certificates for finite progression-free sets

Bit `i` of a natural number marks the integer `i`. For a positive difference `d`,
intersecting the mask with its shifts by `d`, `2*d`, … leaves precisely the
possible starting positions of progressions. The cardinality counts only bits
in the closed interval `[1,N]`.

Checked with Lean 4.33.1 against google-deepmind/formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The use of the first two entries
to bound the step and the supremum argument follow the finite-set method in
eilamc14/open-math-agents, `research/erdos142/Interval116.lean`, commit
`eba7cfbb699c369b8e53772e67cc88a1123fa65d`.
-/

namespace ProgressionMask

def members (mask N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => mask.testBit a)

/-- Starts of progressions with `j+1` terms and difference `d`. -/
def starts (mask d : ℕ) : ℕ → ℕ
  | 0 => mask
  | j+1 => starts mask d j &&& (mask >>> ((j+1)*d))

theorem starts_of_progression {mask d a : ℕ} (j : ℕ)
    (h : ∀ i ≤ j, mask.testBit (a+i*d) = true) : (starts mask d j).testBit a = true := by
  induction j with
  | zero => simpa [starts] using h 0 (by omega)
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

def hasNoStarts (mask k N : ℕ) : Bool :=
  (List.range N).all (fun j => starts mask (j+1) (k-1) == 0)

theorem free_of_no_starts {mask k N : ℕ} (hk : 1 < k)
    (check : hasNoStarts mask k N = true) :
    (↑(members mask N) : Set ℕ).IsAPOfLengthFree k := by
  rintro t ht ⟨a, d, hcard, heq⟩
  by_cases hd : d = 0
  · have sub : t ⊆ {a} := by
      intro x hx
      rw [heq] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [hd]
    have hc := Set.encard_le_encard sub
    change t.encard = (k : ℕ∞) at hcard
    simpa [hcard] using hc
  · have entry (i : ℕ) (hi : i < k) : a + i*d ∈ members mask N := by
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    have second : a + d ∈ members mask N := by simpa using entry 1 hk
    have d_bound := (Finset.mem_Icc.mp (Finset.mem_filter.mp second).1).2
    have hz := List.all_eq_true.mp check (d-1) (List.mem_range.mpr (by omega))
    have hzero : starts mask d (k-1) = 0 := by
      simpa [show d-1+1=d by omega] using hz
    have bit := starts_of_progression (mask := mask) (a := a) (d := d) (k-1)
      (fun i hi => (Finset.mem_filter.mp (entry i (by omega))).2)
    simp [hzero] at bit

/-- A verified mask certifies a lower bound for the original Erdős extremal function. -/
theorem lower_of_mask (k N size mask : ℕ) (hk : 1 < k)
    (hsize : (members mask N).card = size) (check : hasNoStarts mask k N = true) :
    size ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hT
  · exact ⟨members mask N, Finset.filter_subset _ _, free_of_no_starts hk check, hsize⟩


theorem six_174 : 107 ≤ Erdos142.r 6 174 := by
  apply lower_of_mask 6 174 107 46339785384297546920555408466841933681537854639630302 <;> decide +kernel

theorem six_182 : 112 ≤ Erdos142.r 6 182 := by
  apply lower_of_mask 6 182 112 11394844908112391818715515401291702915565706917904840638 <;> decide +kernel

theorem six_193 : 117 ≤ Erdos142.r 6 193 := by
  apply lower_of_mask 6 193 117 24298457629008280001968795473066746801555723789630004772382 <;> decide +kernel

theorem six_216 : 128 ≤ Erdos142.r 6 216 := by
  apply lower_of_mask 6 216 128 108805671300480592074750715808952649130321160368060694222013003710 <;> decide +kernel

theorem six_217 : 128 ≤ Erdos142.r 6 217 := by
  apply lower_of_mask 6 217 128 108805671300480592074750715808952649130321160368060694222013003710 <;> decide +kernel

theorem six_218 : 129 ≤ Erdos142.r 6 218 := by
  apply lower_of_mask 6 218 129 815317062234123167238556172007843336037935978614241043078664216310 <;> decide +kernel

theorem six_233 : 138 ≤ Erdos142.r 6 233 := by
  apply lower_of_mask 6 233 138 24043470738599095027950026247989619127637390565606527613152897914889182 <;> decide +kernel

theorem six_234 : 139 ≤ Erdos142.r 6 234 := by
  apply lower_of_mask 6 234 139 54323412522783790137597225161173993597568954324531720167408607052672886 <;> decide +kernel

theorem six_256 : 154 ≤ Erdos142.r 6 256 := by
  apply lower_of_mask 6 256 154 227848946554363978391374150043249355172068616637713717353655540239602680788926 <;> decide +kernel

theorem six_257 : 154 ≤ Erdos142.r 6 257 := by
  apply lower_of_mask 6 257 154 227848946554363978391374150043249355172068616637713717353655540239602680788926 <;> decide +kernel

theorem six_258 : 154 ≤ Erdos142.r 6 258 := by
  apply lower_of_mask 6 258 154 227848946554363978391374150043249355172068616637713717353655540239602680788926 <;> decide +kernel

theorem six_259 : 154 ≤ Erdos142.r 6 259 := by
  apply lower_of_mask 6 259 154 227848946554363978391374150043249355172068616637713717353655540239602680788926 <;> decide +kernel

theorem six_260 : 154 ≤ Erdos142.r 6 260 := by
  apply lower_of_mask 6 260 154 227848946554363978391374150043249355172068616637713717353655540239602680788926 <;> decide +kernel

theorem six_261 : 155 ≤ Erdos142.r 6 261 := by
  apply lower_of_mask 6 261 155 3933195802148482231945645670321262406476708125938211766616298228492822829266878 <;> decide +kernel

theorem six_262 : 155 ≤ Erdos142.r 6 262 := by
  apply lower_of_mask 6 262 155 3933195802148482231945645670321262406476708125938211766616298228492822829266878 <;> decide +kernel

theorem six_263 : 155 ≤ Erdos142.r 6 263 := by
  apply lower_of_mask 6 263 155 3933195802148482231945645670321262406476708125938211766616298228492822829266878 <;> decide +kernel

theorem six_277 : 161 ≤ Erdos142.r 6 277 := by
  apply lower_of_mask 6 277 161 423000401992050196398769606360221591763492425889087069286701065231614387578521968374 <;> decide +kernel

theorem six_278 : 161 ≤ Erdos142.r 6 278 := by
  apply lower_of_mask 6 278 161 591417323554444816829551450543949650582980884494232076362612068578606879413791668158 <;> decide +kernel

theorem six_279 : 162 ≤ Erdos142.r 6 279 := by
  apply lower_of_mask 6 279 162 1562751769667309352289282403955709103904184304020301836988518273448059022016395917246 <;> decide +kernel

theorem six_280 : 162 ≤ Erdos142.r 6 280 := by
  apply lower_of_mask 6 280 162 1562751769667309352289282403955709103904184304020301836988518273448059022016395917246 <;> decide +kernel

theorem six_281 : 163 ≤ Erdos142.r 6 281 := by
  apply lower_of_mask 6 281 163 6251007078669237409157129615822836415616737216081207347954073093792236088069874441974 <;> decide +kernel

theorem six_282 : 163 ≤ Erdos142.r 6 282 := by
  apply lower_of_mask 6 282 163 6251007078669237409157129615822836415616737216081207347954073093792236088069874441974 <;> decide +kernel

theorem six_283 : 163 ≤ Erdos142.r 6 283 := by
  apply lower_of_mask 6 283 163 6251007078669237409157129615822836415616737216081207347954073093792236088069874441974 <;> decide +kernel

theorem six_284 : 163 ≤ Erdos142.r 6 284 := by
  apply lower_of_mask 6 284 163 6251007078669237409157129615822836415616737216081207347954073093792236088069874441974 <;> decide +kernel

theorem six_285 : 163 ≤ Erdos142.r 6 285 := by
  apply lower_of_mask 6 285 163 122324062908403891679909751103067778763531379427943760802140121181590966459911246835578 <;> decide +kernel

theorem six_286 : 164 ≤ Erdos142.r 6 286 := by
  apply lower_of_mask 6 286 164 200032226517415597093028147706330765288043578164400555515941846926116888671119170330306 <;> decide +kernel

theorem six_306 : 175 ≤ Erdos142.r 6 306 := by
  apply lower_of_mask 6 306 175 256470676898515060305178619584288203362141161442193152767223803556380359658713567928501860286 <;> decide +kernel

#print axioms lower_of_mask
#print axioms six_174
#print axioms six_182
#print axioms six_193
#print axioms six_216
#print axioms six_217
#print axioms six_218
#print axioms six_233
#print axioms six_234
#print axioms six_256
#print axioms six_257
#print axioms six_258
#print axioms six_259
#print axioms six_260
#print axioms six_261
#print axioms six_262
#print axioms six_263
#print axioms six_277
#print axioms six_278
#print axioms six_279
#print axioms six_280
#print axioms six_281
#print axioms six_282
#print axioms six_283
#print axioms six_284
#print axioms six_285
#print axioms six_286
#print axioms six_306

end ProgressionMask
