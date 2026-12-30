import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.SectionFourPairCoordinateTransport

noncomputable section

open WithConv Representation
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule

universe u

variable {A B C g h l : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q₀ : GKCoordinates C g} [Q₀.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (M : NormalizedData Q L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "T" => (M.parameterFunctor ξ hQ).obj Z
local notation "Pp" => N.parabolicData.parabolic
local notation "Qp" => M.parabolicData.parabolic
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "ε₁" => M.parameterEvaluation hQ ξ Z

/-- Evaluating the normalized restriction on compact algebraic points
retains the inducing evaluation and the twisted Lie action. -/
theorem exists_parameterEvaluation_restriction_pointMap
    (r : GKCoordinates.CompactRestriction P Q₀) (j : h →ₗ⁅ℂ⁆ g)
    (hj : j.comp Q.inclusion = Q₀.inclusion)
    (hja : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
      Q₀.adjoint.coact.comp j.toLinearMap)
    (a : Qp →ₗ⁅ℂ⁆ Pp)
    (hinc : (Pp).incl.comp a = j.comp (Qp).incl)
    (hproj : N.parabolicData.projection.comp a = M.parabolicData.projection)
    (hcoord : M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap.comp
      r.coordinate.toCoalgHom.toLinearMap = N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (ψ : PairCharacter Q) (hψ : (ψ.value : C) = 1)
    (hχ : (χ.value : B) = 1) (hξ : (ξ.value : B) = 1)
    (hdiff : ∀ X : Qp, M.halfDensity.differential X + ξ.differential X =
      N.halfDensity.differential (a X) + χ.differential (a X) + ψ.differential X.val) :
    ∃ F : Representation.IntertwiningMap
        ((pointRepresentation (S).coaction).comp (BialgHom.mapDomain r.coordinate))
        (pointRepresentation (T).coaction),
      (ε₁).comp F.toLinearMap = (ε) ∧
      ∀ (X : h) (v : (S).V), F ((S).action (j X) v + ψ.differential X • v) =
        (T).action X (F v) := by
  let S₀ := (Representations.restrictLieFunctor j hj hja).obj (Representations.restrictCompact r (S))
  let S₁ := pairCharacterTwist ψ S₀
  obtain ⟨F, ⟨hF, hE⟩, _⟩ := N.existsUnique_parameterEvaluation_restriction M hP hQ χ ξ Z
    r j hj hja a hinc hproj hcoord ψ hψ hχ hξ hdiff
  have hc : S₁.coaction = corestrictRationalComodule r.coordinate.toCoalgHom (S).coaction :=
    (twist_coaction_of_compact_value_one ψ S₀ hψ).trans
      ((Representations.inflate_coaction j hj hja (Representations.restrictCompact r (S))).trans
        (Representations.restrictCompact_coaction r (S)))
  have hp (k : WithConv (C →ₐ[ℂ] ℂ)) (v : (S).V) :
      F (atPoint ((BialgHom.mapDomain r.coordinate) k).ofConv (S).coaction v) =
        atPoint k.ofConv (T).coaction (F v) := by
    have h := (atPoint_natural k.ofConv F hF.2.symm v).symm
    have hcoact := congrArg (fun d ↦ atPoint k.ofConv d v) hc
    have hpoint := pairCoordinate_corestrict_atPoint r.coordinate (S).coaction k.ofConv v
    exact (congrArg F (hcoact.trans hpoint)).symm.trans h
  refine ⟨⟨F, fun k ↦ LinearMap.ext (hp k)⟩, hE, ?_⟩
  intro X v
  exact (congrArg F (pairCharacterTwist_action ψ S₀ X v)).symm.trans (hF.1 X v)

end ClassicalFPP.OrdinaryInduction.NormalizedData
