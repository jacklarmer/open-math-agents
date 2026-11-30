import Mathlib

/-!
# Representable functors are sheaves, and the fibred category over `U` is a stack?

Source: https://mathoverflow.net/questions/340111

Question (MathOverflow 340111, 'Significance of some expected results when defining Grothendieck
topology'). Let `C` be a category with a Grothendieck topology and `U` an object of `C`. There are
the representable functor `h_U : Cᵒᵖ → Set`, `V ↦ Hom(V, U)`, and the category fibred in groupoids
`Φ_U : U̲ → C` (the category of arrows `V → U`, with `(V → U) ↦ V`). The asker wants these to
'behave the way we expect, in the sense `h_U` is a sheaf, the category fibered in groupoids `Φ_U`
is a stack', and asks: 'Is it always true that representable functors `h_U` are sheaves? Is it
always true that the CFG `Φ_U` is a stack?'

`main` is the affirmative claim, i.e. the answer 'yes, always' to both questions: for every
category `C`, every Grothendieck topology `J` on `C` and every object `U` of `C`, the presheaf
`h_U` is a `J`-sheaf and `Φ_U` is a `J`-stack. A disproof therefore shows that at least one of
the two answers is 'no'. (Classically the answer is 'no' for both: `h_U` is a sheaf for all `U`
exactly when `J` is subcanonical, and for a category fibred in sets, such as `Φ_U`, being a stack
is the sheaf condition.)

Conventions and reading choices.
* Category: an arbitrary `Category.{v} C` with `C : Type u`, for arbitrary universe levels
  `u` and `v`. No smallness, finiteness, pullbacks or terminal object is assumed.
* Grothendieck topology: Mathlib's `GrothendieckTopology C` (a system of covering sieves). It is
  an arbitrary topology satisfying the axioms and nothing more: no pretopology or subcanonicity
  hypothesis, and the empty sieve may cover.
* `h_U` is `yoneda.obj U : Cᵒᵖ ⥤ Type v`, `V ↦ (V ⟶ U)`. 'Sheaf' is the classical sieve-theoretic
  sheaf condition for a `Type`-valued presheaf, `Presieve.IsSheaf J`: for every covering sieve,
  every compatible family has exactly one amalgamation.
* `Φ_U` is the category `C/U` (objects `V → U`, morphisms the commuting triangles) together with
  the forgetful functor to `C`. Its fibre over `V` is the discrete category on the set
  `Hom(V, U)` and the pullback along `g : V' ⟶ V` is `f ↦ g ≫ f` (see the first two controls below).
  Mathlib defines stacks for pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` (Giraud: descent
  of morphisms for the topology and effective descent for every covering sieve), which is
  equivalent to the language of fibred categories by the Grothendieck construction. So `Φ_U` is
  encoded as the pseudofunctor `fibredOver U` sending `V` to the discrete category on `Hom(V, U)`;
  its Grothendieck construction is `C/U`. (Mathlib does not require the fibres of a stack to be
  groupoids; here they are discrete, hence groupoids.)
* The second question is read as in the introductory paragraph of the source: is the CFG `Φ_U`
  a stack (for the same topology `J`)?
-/

universe u v

open CategoryTheory Opposite

namespace OMA.S_mo_340111

/-- The category fibred in groupoids `Φ_U : C/U → C` of an object `U`, as the pseudofunctor
`V ↦ Discrete (V ⟶ U)` (the representable presheaf `h_U` viewed as a presheaf of discrete
categories). The fibre over `V` has the morphisms `V ⟶ U` as objects and only identities as
morphisms; pullback along `g` is precomposition with `g`. -/
def fibredOver {C : Type u} [Category.{v} C] (U : C) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, v} :=
  (yoneda.obj U ⋙ typeToCat).toPseudofunctor'

/-- Control: the fibre of `fibredOver U` over `V` is the discrete category on `V ⟶ U`. -/
example {C : Type u} [Category.{v} C] (U V : C) :
    (fibredOver U).obj (.mk (op V)) = Cat.of (Discrete (V ⟶ U)) := rfl

/-- Control: pulling back along `f : V' ⟶ V` sends `g : V ⟶ U` to `f ≫ g`. -/
example {C : Type u} [Category.{v} C] (U : C) {V V' : C} (f : V' ⟶ V) (g : V ⟶ U) :
    ((fibredOver U).map f.op.toLoc).toFunctor.obj (Discrete.mk g) = Discrete.mk (f ≫ g) := rfl

/-- Control: `h_U` is a `J`-sheaf for every `U` exactly when `J` is subcanonical, so the first
conjunct of `main` holds for the subcanonical topologies and only for them. -/
example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    (∀ U : C, Presieve.IsSheaf J (yoneda.obj U)) ↔ J.Subcanonical :=
  ⟨fun h => GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj J h,
   fun h U => @GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ _ J h
     (yoneda.obj U) _⟩

/-- Is it always true that `h_U` is a sheaf and that the CFG `Φ_U` is a stack? -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] (J : GrothendieckTopology C) (U : C),
      Presieve.IsSheaf J (yoneda.obj U) ∧ (fibredOver U).IsStack J := by
  sorry

end OMA.S_mo_340111
