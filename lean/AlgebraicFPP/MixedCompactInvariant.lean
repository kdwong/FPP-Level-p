import ClassicalFPP.SectionThreeAlgebraicMixedPairing
import ClassicalFPP.CompactAlgebraicCoordinateFunctional
import ClassicalFPP.PairHermitianDual

/-! The compact invariance of the mixed pairing for arbitrary inducing fibres. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open WithConv RationalComodule
variable {A g E : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : GKCoordinates A g} [R : P.Presentation] (X Y : Representations.{0} P)
  (γ : PairConjugation P) (e : X.V →ₗ[ℂ] E) (f : Y.V →ₗ[ℂ] E)
  (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (Λ : Module.Dual ℂ A)
local notation "C" => mixedEvaluationCoefficient γ.coordinate R.separates X.coaction Y.coaction e f b
local notation "H" => GKCoordinates.algebraicMixedEvaluationForm X Y γ.coordinate R.separates e f b Λ

theorem mixed_coefficient_translate (k : WithConv (A →ₐ[ℂ] ℂ)) (x : X.V) (y : Y.V) :
    (C) (atPoint (γ.coordinate.point k).ofConv X.coaction x)
      (atPoint k.ofConv Y.coaction y) =
      atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ A A) ((C) x y) := by
  apply R.separates
  intro p
  let l := toConv p
  change l.ofConv _ = l.ofConv _
  rw [regular_eval_atPoint]
  change l.ofConv _ = (l * k).ofConv _
  rw [mixedEvaluationCoefficient_atPoint,mixedEvaluationCoefficient_atPoint,
    γ.coordinate.point_mul,atPoint_convMul,atPoint_convMul]

theorem mixed_compact_invariant
    (hr : ∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ a,
      Λ (atPoint k.ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = Λ a)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (x : X.V) (y : Y.V) :
    (H) (atPoint (γ.coordinate.point k).ofConv X.coaction x)
      (atPoint k.ofConv Y.coaction y) = (H) x y := by
  change Λ ((C) _ _) = Λ ((C) x y)
  rw [mixed_coefficient_translate X Y γ e f b,hr]

end ClassicalFPP.ABPTV
