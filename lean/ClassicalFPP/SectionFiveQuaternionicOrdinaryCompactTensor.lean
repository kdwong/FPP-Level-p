import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactCoefficient
import ClassicalFPP.SectionFiveQuaternionicResidualIrreducible
import ClassicalFPP.PairTensorFoldCoordinates

/-! The full prescribed quaternionic compact coefficient of actual ordinary induction. -/

noncomputable section
open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (lam : Fin s → ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "W" => (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The prescribed symmetric coordinates in every line identify the
actual finite inducing coefficient with its original external tensor. -/
def quaternionicResidualOrdinarySymmetricCoefficientCoordinates : (Z).V ≃ₗ[ℂ] W :=
  pairTensorFoldCoordinates
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i))

local notation "C" => quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam

private theorem span_range_top_of_coordinates
    {V₁ V₂ G₁ : Type} [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (e : V₁ ≃ₗ[ℂ] V₂) (f : G₁ → V₁)
    (h : Submodule.span ℂ (Set.range (fun g ↦ e (f g))) = ⊤) :
    Submodule.span ℂ (Set.range f) = ⊤ := by
  apply (Submodule.map_injective_of_injective e.injective)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp]
  exact h

private theorem symmetric_at_unitary (i : Fin s) (k : ℕ)
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
    (v : (quaternionicResidualOrdinarySymmetricLine s m i k).V) :
    quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
      (atPoint (quaternionicResidualOrdinaryOriginalCompactEval s m g)
        (quaternionicResidualOrdinarySymmetricLine s m i k).coaction v) =
      quaternionicLineComplexSymmetricPower k (quaternionicCompactLineUnits (g.1 i))
        (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k v) :=
  (congrArg (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k)
    (quaternionicResidualOrdinaryNormalizedSymmetricLine_atPoint s m i k 0
      (quaternionicResidualOrdinaryOriginalCompactEval s m g) v)).symm.trans
        (quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atOriginalCompact
          s m i k 0 g v)

/-- At the prescribed original compact factors, the actual coefficient
has exactly the paper's quaternionic external tensor action. -/
theorem quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atOriginalCompact
    (x : Fin s → ℝ)
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
    (v : (Z).V) :
    (C) (atPoint (quaternionicResidualOrdinaryOriginalCompactEval s m g) (Z).coaction v) =
      quaternionicResidualCompactCoefficient lam x g ((C) v) := by
  let p := quaternionicResidualOrdinaryOriginalCompactEval s m g
  have h := pairTensorFoldCoordinates_atPoint
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i)) p
    (fun i ↦ quaternionicLineComplexSymmetricPower (lam i) (quaternionicCompactLineUnits (g.1 i)))
    (fun i ↦ symmetric_at_unitary s m i (lam i) g)
  exact (LinearMap.congr_fun h v).trans
    (congrArg (fun f ↦ f ((C) v)) (quaternionicResidualCompactCoefficient_apply lam x g)).symm

attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficientCoordinates

/-- The inverse image of the original highest tensor generates the
actual compact coefficient under the prescribed compact product. -/
theorem quaternionicResidualOrdinarySymmetricCoefficient_cyclic :
    Submodule.span ℂ (Set.range (fun g :
      (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m ↦
      atPoint (quaternionicResidualOrdinaryOriginalCompactEval s m g) (Z).coaction
        ((C).symm (quaternionicResidualCoefficientHighest lam)))) = ⊤ := by
  apply span_range_top_of_coordinates (V₂ := W) C
  simpa only [quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atOriginalCompact
    s m lam (fun _ ↦ 0), LinearEquiv.apply_symm_apply] using
      quaternionicResidualCompactCoefficient_cyclic (m := m) lam (fun _ ↦ 0)

end ClassicalFPP.SectionFive
