import ClassicalFPP.SectionFiveQuaternionicOrdinaryRootGrades
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalTrace

/-! The actual half-density on the central Cartan direction of each quaternionic line. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private theorem halfSum_refined_on_zero_root_annihilator
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g) (Y Z : C.h)
    (hp : ∀ α : C.h.root, 0 < (α.val C.positiveElement).re → 0 ≤ (α.val Y).re)
    (hn : ∀ α : C.h.root, 0 < (α.val Y).re → 0 < (α.val C.positiveElement).re)
    (hz : ∀ α : C.h.root, (α.val Y).re = 0 → α.val Z = 0) :
    (1 / 2 : ℂ) * ∑ α ∈ Finset.univ.filter
      (fun α : C.h.root ↦ 0 < (α.val Y).re), α.val Z = C.rho Z := by
  unfold PositiveCartan.rho
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α _
  change (if 0 < (α.val Y).re then α.val Z else 0) =
    (if 0 < (α.val C.positiveElement).re then α.val Z else 0)
  by_cases hc : 0 < (α.val Y).re
  · simp only [if_pos hc, if_pos (hn α hc)]
  · by_cases hf : 0 < (α.val C.positiveElement).re
    · have hzero : (α.val Y).re = 0 := le_antisymm (not_lt.mp hc) (hp α hf)
      simp only [if_neg hc, if_pos hf, hz α hzero]
    · simp only [if_neg hc, if_neg hf]

namespace SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "C" => quaternionicResidualOrdinaryPositiveCartan s m
local notation "Y" => quaternionicOrdinarySplitCartanElement s m
local notation "Z" i => quaternionicOrdinaryLineCenter s m i

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- On a central line direction, the actual ordinary half-density is
exactly the full positive-root half-sum. -/
theorem quaternionicOrdinaryHalfDensity_lineCenter_eq_rho (i : Fin s) :
    (N).halfDensity.differential (quaternionicOrdinaryCartanLift s m (Z i)) = (C).rho (Z i) :=
  (quaternionicOrdinaryHalfDensity_cartan s m (Z i)).trans
    (halfSum_refined_on_zero_root_annihilator C Y (Z i)
      (quaternionicOrdinaryPositiveRoot_split_nonnegative s m)
      (quaternionicOrdinarySplitPositiveRoot_positive s m)
      (fun α hα ↦ quaternionicOrdinaryZeroRoot_lineCenter s m α i hα))

/-- The full half-sum on the central line direction is the sum of its
two already established defining-coordinate coefficients. -/
theorem quaternionicOrdinaryRho_lineCenter (i : Fin s) :
    (C).rho (Z i) = 2 * (m : ℂ) + 4 * i.val + 3 := by
  rw [quaternionicOrdinaryRho_apply]
  simp only [quaternionicOrdinaryLineCenter, quaternionicOrdinaryCartanCoordinates_parameter]
  simp [quaternionicOrdinaryLineCenterCoordinates, quaternionicOrdinaryChamberCoordinates,
    quaternionicOrdinaryChamberMagnitudes, Fintype.sum_sum_type, Pi.single_apply,
    apply_ite, mul_ite, Finset.sum_ite_eq']
  push_cast
  ring

/-- The exact original half-density value on the central direction of line i. -/
theorem quaternionicOrdinaryHalfDensity_lineCenter (i : Fin s) :
    (N).halfDensity.differential (quaternionicOrdinaryCartanLift s m (Z i)) =
      2 * (m : ℂ) + 4 * i.val + 3 :=
  (quaternionicOrdinaryHalfDensity_lineCenter_eq_rho s m i).trans
    (quaternionicOrdinaryRho_lineCenter s m i)

end SectionFive
end ClassicalFPP
