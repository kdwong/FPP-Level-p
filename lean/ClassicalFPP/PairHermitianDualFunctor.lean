import ClassicalFPP.PairHermitianDual
import ClassicalFPP.PairRestrictedDualFunctor

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g} (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)

local notation "C" => fun X ↦ conjugateModule X γ hB
local notation "e" => fun X ↦ ConjugateSpace.of (PairModule.V X)

theorem conjugateModule_action_apply (X : PairModule.{u} P) (x : g) (v : X.V) :
    (C X).action x (e X v) = e X (X.action (γ.lie x) v) := by
  change e X (X.action (γ.lie x) ((e X).symm (e X v))) = _
  rw [(e X).symm_apply_apply]

/-- Scalar conjugation transports algebraic pair homomorphisms. -/
def conjugatePairMap {X Y : PairModule.{u} P} (f : X ⟶ Y) : C X ⟶ C Y := by
  let F : (C X).V →ₗ[ℂ] (C Y).V :=
    (e Y).toLinearMap.comp ((linearMap f).comp (e X).symm.toLinearMap)
  have he (v : X.V) : F (e X v) = e Y (linearMap f v) := by
    change e Y (linearMap f ((e X).symm (e X v))) = _
    rw [(e X).symm_apply_apply]
  refine ofMap F ⟨?_, ?_⟩
  · intro x z
    obtain ⟨v, rfl⟩ := (e X).surjective z
    calc
      F ((C X).action x (e X v)) = F (e X (X.action (γ.lie x) v)) :=
        congrArg F (conjugateModule_action_apply γ hB X x v)
      _ = e Y (linearMap f (X.action (γ.lie x) v)) := he _
      _ = e Y (Y.action (γ.lie x) (linearMap f v)) :=
        congrArg (e Y) ((morphism_intertwines f).1 (γ.lie x) v)
      _ = _ := (conjugateModule_action_apply γ hB Y x _).symm.trans
        (congrArg ((C Y).action x) (he v).symm)
  · symm
    apply colinear_of_algebraicPoints hB
    intro p z
    obtain ⟨v, rfl⟩ := (e X).surjective z
    let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
    have hc (X : PairModule.{u} P) (v : X.V) :
        atPoint p (C X).coaction (e X v) = e X (atPoint (γ.coordinate.point q).ofConv X.coaction v) :=
      conjugateCoaction_atPoint γ.coordinate X.coaction hB q v
    have hf : ((linearMap f).rTensor B).comp X.coact = Y.coact.comp (linearMap f) :=
      (morphism_intertwines f).2.symm
    calc
      F (atPoint p (C X).coaction (e X v)) =
          F (e X (atPoint (γ.coordinate.point q).ofConv X.coaction v)) := congrArg F (hc X v)
      _ = e Y (linearMap f (atPoint (γ.coordinate.point q).ofConv X.coaction v)) := he _
      _ = e Y (atPoint (γ.coordinate.point q).ofConv Y.coaction (linearMap f v)) :=
        congrArg (e Y) (atPoint_natural (γ.coordinate.point q).ofConv _ hf v).symm
      _ = _ := (hc Y (linearMap f v)).symm.trans (congrArg (atPoint p (C Y).coaction) (he v).symm)

@[simp] theorem conjugatePairMap_apply {X Y : PairModule.{u} P} (f : X ⟶ Y) (v : X.V) :
    linearMap (conjugatePairMap γ hB f) (e X v) = e Y (linearMap f v) := by
  change e Y (linearMap f ((e X).symm (e X v))) = _
  rw [(e X).symm_apply_apply]

/-- Complex conjugation is a functor on modules for a real algebraic pair. -/
def conjugateFunctor : PairModule.{u} P ⥤ PairModule.{u} P where
  obj X := C X
  map f := conjugatePairMap γ hB f
  map_id X := by
    apply hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := (e X).surjective w
    exact conjugatePairMap_apply γ hB (𝟙 X) v
  map_comp f g := by
    apply hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := (e _).surjective w
    change linearMap (conjugatePairMap γ hB (f ≫ g)) (e _ v) =
      linearMap (conjugatePairMap γ hB g) (linearMap (conjugatePairMap γ hB f) (e _ v))
    rw [conjugatePairMap_apply, conjugatePairMap_apply, conjugatePairMap_apply,
      linearMap_comp, LinearMap.comp_apply]

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- Rational Hermitian duality is contravariant on algebraic pair modules. -/
def restrictedHermitianDualFunctor : (PairModule.{u} P)ᵒᵖ ⥤ PairModule.{u} P :=
  (conjugateFunctor γ hB).op ⋙ restrictedDualFunctor hB hP

end ClassicalFPP.PairModule

