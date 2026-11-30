import Mathlib

/-!
# Regular functions versus holomorphic functions on a smooth affine variety

Source: https://mathoverflow.net/questions/323087

The question: for an affine smooth variety `X` over `ℂ`, with `X^an` its associated complex
analytic space and `𝒪`, `𝒪^an` the two structure sheaves, is the natural map
`𝒪(X) → 𝒪^an(X^an)` injective? The asker expects 'yes, trivially' (a regular function induces the
holomorphic function it defines on `X^an`) and wants to be sure nothing is missed. The affirmative
claim is what is stated below as `main`.

## The model (Mathlib has no analytification and no complex analytic spaces)

* `X` is `Spec A` for `A = ℂ[x₁, …, xₙ] / I`, written `MvPolynomial (Fin n) ℂ ⧸ I`, for an
  arbitrary `n : ℕ` (`n = 0` and the empty variety `I = ⊤` are allowed) and an arbitrary ideal
  `I`. Every affine scheme of finite type over `ℂ` has this form (pick generators of the
  coordinate ring), so quantifying over all `n` and `I` covers every affine variety over `ℂ`.
  `X` is affine, so `𝒪(X) = Γ(X, 𝒪_X) = A`.
* 'smooth variety over `ℂ`' is the pair of hypotheses `Algebra.Smooth ℂ A` (Mathlib's smooth
  algebras: formally smooth and finitely presented, i.e. `X → Spec ℂ` is smooth) and
  `IsReduced A` (a variety is a reduced scheme of finite type). The second hypothesis adds nothing
  to the first on paper, because a smooth scheme over a field is reduced; Mathlib does not contain
  that implication, so reducedness is recorded as the 'variety' part. Irreducibility or
  connectedness of `X` is NOT assumed: the statement is made for every such `X`, hence also for
  irreducible ones, whichever convention for 'variety' is used.
* `X^an` has underlying set `X(ℂ) = V(I) = {z ∈ ℂⁿ | p z = 0 for all p ∈ I}` (the closed points of
  `X`; Mathlib's `MvPolynomial.zeroLocus ℂ I`) with the analytic topology, i.e. the subspace
  topology of `ℂⁿ`; its complex structure is that of the closed analytic subspace `V(I) ⊆ ℂⁿ`.
  For smooth `X` it is a closed complex submanifold of `ℂⁿ`.
* `𝒪^an(X^an)` is the ring of functions `g : V(I) → ℂ` that are locally restrictions of holomorphic
  functions: every `z ∈ V(I)` has an open neighbourhood `U ⊆ ℂⁿ` and a holomorphic `h : U → ℂ` with
  `g = h` on `V(I) ∩ U`. These are the global sections of the structure sheaf of the reduced
  complex space `V(I)`, which is `X^an` because `X` is smooth (a holomorphic function on a
  complex submanifold extends holomorphically to a neighbourhood of each of its points).
  Holomorphic on an open `U ⊆ ℂⁿ` means `DifferentiableOn ℂ h U` (complex differentiable on the
  open set `U`; by Osgood's lemma this is the same as being given locally by convergent power
  series). The complex structure of `X^an` does not depend on the chosen presentation of `X`, and
  the statement is made for all presentations at once.
* The natural map `𝒪(X) → 𝒪^an(X^an)` sends the class of a polynomial `p` to the function
  `z ↦ p z` on `V(I)` (the holomorphic function a regular function induces on `X^an`). It is well
  defined because elements of `I` vanish on `V(I)` and polynomial functions are holomorphic on all
  of `ℂⁿ`; both facts are proved inside the definition `regularToHolomorphic`.
* Only the composite map is formalized. The factorization through `Γ(X^an, f⁻¹𝒪)` in the question
  only describes how the map is built; injectivity of the composite implies injectivity of the
  first map of that factorization.

There are no junk values: no division, no natural subtraction, no choice.
-/

namespace OMA.S_mo_323087

open MvPolynomial

/-- `g` is a holomorphic function on the analytic set `Z ⊆ ℂⁿ`: around every point of `Z` it is
the restriction to `Z` of a holomorphic function `h` on an open neighbourhood `U` of that point in
`ℂⁿ` (that is, `h` is complex differentiable on the open set `U`). -/
def IsHolomorphicOn {n : ℕ} (Z : Set (Fin n → ℂ)) (g : Z → ℂ) : Prop :=
  ∀ z : Z, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ (z : Fin n → ℂ) ∈ U ∧
    ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w : Z, (w : Fin n → ℂ) ∈ U → g w = h w

/-- `𝒪^an(Z)`: the holomorphic functions on the analytic set `Z ⊆ ℂⁿ`, the global sections of the
structure sheaf of the complex space `Z` (reduced structure). -/
def HolomorphicFunctions {n : ℕ} (Z : Set (Fin n → ℂ)) : Type :=
  {g : Z → ℂ // IsHolomorphicOn Z g}

/-- The natural map `𝒪(X) → 𝒪^an(X^an)` for `X = Spec (ℂ[x₁, …, xₙ] / I)`, where
`X^an = V(I) = zeroLocus ℂ I ⊆ ℂⁿ`: the class of a polynomial `p` goes to the function
`z ↦ p z` on `V(I)`. -/
noncomputable def regularToHolomorphic {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    (MvPolynomial (Fin n) ℂ ⧸ I) → HolomorphicFunctions (zeroLocus ℂ I) :=
  fun a =>
    ⟨fun z => Ideal.Quotient.liftₐ I (aeval (z : Fin n → ℂ))
        (fun p hp => (mem_zeroLocus_iff.1 z.2) p hp) a,
     by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      intro z
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun w => eval w p,
        (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn, ?_⟩
      intro w _
      rfl⟩

/-- For every affine smooth variety `X = Spec (ℂ[x₁, …, xₙ] / I)` over `ℂ`, the natural map from
the regular functions `𝒪(X)` to the holomorphic functions `𝒪^an(X^an)` on the associated complex
analytic space `X^an = V(I) ⊆ ℂⁿ` is injective. -/
theorem main : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
    Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ I) →
    IsReduced (MvPolynomial (Fin n) ℂ ⧸ I) →
    Function.Injective (regularToHolomorphic I) := by
  sorry

end OMA.S_mo_323087
