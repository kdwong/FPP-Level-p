import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.LanglandsImageMultiplicity
import AlgebraicFPP.SpinOrdinaryEvaluation

/-! Compact Frobenius reciprocity on the common space of the deformation. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 540000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix OrdinaryInduction LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

abbrev planeSource (μ : CompactType A) : TauCeti.Comodule ℂ B (Fin μ.dim → ℂ) :=
  letI := μ.action
  Corestrict N.parabolicData.compact.coordinate.toCoalgHom

local notation "ray₀" => ordinaryRay N Z
local notation "eval₀" χ:max => (N.parameterEvaluation P.preservesBracket χ Z)

/-- The compact coefficient on every copy of a fixed type, including
the change of coordinates at the origin. -/
theorem plane_copies
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : ((χ (origin.val : ℂ)).value : B) = 1) (hP : P.AdjointDefinedOverReal)
    (C : CompactAction κ (P.pairCoordinatesConjugation hP) (ray₀ χ))
    (F : C.F ≃ₗ[ℂ] Z.V)
    (hF : ∀ x, F (C.ev x) = (eval₀ (χ (origin.val : ℂ))) (C.E origin x))
    (μ : CompactType A) :
    letI := planeSource N μ
    letI := Z.coaction
    ∃ p : (typeAt κ μ).IntertwiningMap (compactAt κ (ray₀ χ origin)) →ₗ[ℂ]
        Hom ℂ B (Fin μ.dim → ℂ) Z.V,
      Function.Injective p ∧ ∀ m x, p m x = F (C.ev (m x)) := by
  let _ := planeSource N μ
  let _ := Z.coaction
  let t := χ (origin.val : ℂ)
  let _ := μ.action
  let _ := (ray₀ χ origin).coaction
  let q := (multiplicityPostEquiv (typeAt κ μ) (C.E origin)).trans
    (restrictionHomEquiv κ hκ μ.action (ray₀ χ origin).coaction).symm
  let p := (N.parameterEvaluationFixedFibre P.preservesBracket t Z μ.action hc).comp q.toLinearMap
  have he (m) (x) : p m x = F (C.ev (m x)) := by
    rw [hF]
    exact N.parameterEvaluationFixedFibre_apply P.preservesBracket t Z μ.action hc (q m) x
  refine ⟨p,?_,he⟩
  intro m n hm
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change m x = n x
  apply sub_eq_zero.mp
  apply C.separates
  intro k
  change C.ev (compactAt κ (ray₀ χ origin) k (m x - n x)) = 0
  rw [map_sub,← m.isIntertwining _ _ k x,← n.isIntertwining _ _ k x,map_sub,sub_eq_zero]
  apply F.injective
  exact (he m _).symm.trans
    ((congrArg (fun f ↦ f (typeAt κ μ k x)) hm).trans (he n _))

#print axioms plane_copies
end ClassicalFPP.SectionSeven
