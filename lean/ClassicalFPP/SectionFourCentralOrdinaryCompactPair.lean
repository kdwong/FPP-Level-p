import AlgebraicFPP.RealCompactQuotient
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.Symplectic.Restriction
import ClassicalFPP.SectionFourCentralOrdinaryCompact
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.CorestrictionTensor
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! The rational compact stabilizer acts on the original central split grading. -/

noncomputable section

open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "A" => ℂ ⊗[ℝ] K
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- Complexification of the full rational compact stabilizer restriction. -/
def centralOriginalOrdinaryComplexRestriction : A →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (centralOriginalOrdinaryCompactRestriction s hs).hom

theorem centralOriginalOrdinaryComplexRestriction_surjective :
    Function.Surjective (centralOriginalOrdinaryComplexRestriction s hs) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
    obtain ⟨y, rfl⟩ := centralOriginalOrdinaryCompactRestriction_surjective s hs x
    exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

def centralOriginalOrdinaryComplexGenericMatrix : Matrix Idx Idx B :=
  (centralOriginalOrdinaryGenericMatrix s hs).map
    (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)

theorem centralOriginalOrdinaryComplexGenericMatrix_restriction :
    centralOriginalOrdinaryComplexGenericMatrix s hs =
      (compactComplexDefiningMatrix n).map
        (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom := by
  rw [centralOriginalOrdinaryComplexGenericMatrix,
    centralOriginalOrdinaryGenericMatrix_restriction]
  ext i j
  rfl

theorem centralOriginalOrdinaryComplexGenericMatrix_commute_split :
    Commute (centralOriginalOrdinaryComplexGenericMatrix s hs)
      ((centralRegularRealSplit s hs).val.map (algebraMap ℝ B)) := by
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have h := congrArg (fun M : Matrix Idx Idx O ↦ M.map f)
    (centralOriginalOrdinaryGenericMatrix_commute_split s hs).eq
  have hf : ((centralRegularRealSplit s hs).val.map (algebraMap ℝ O)).map f =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ B) := by
    ext i j
    exact f.commutes _
  rw [Matrix.map_mul, Matrix.map_mul, hf] at h
  exact h

theorem centralOriginalOrdinaryComplexSplit_matrix :
    (symplecticComplexification (centralRegularComplexSplit s hs)).val.map
        (algebraMap ℂ B) =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ B) := by
  rw [centralRegularComplexSplit, symplecticComplexification_tmul, one_smul]
  ext i j
  change algebraMap ℂ B ((centralRegularRealSplit s hs).val i j : ℂ) =
    algebraMap ℝ B ((centralRegularRealSplit s hs).val i j)
  exact IsScalarTower.algebraMap_apply ℝ ℂ B _

/-- The actual restricted rational adjoint coaction fixes the chosen
central real split element. -/
theorem centralOriginalOrdinaryAdjoint_fixes_split :
    (coordinateRestrictedPair (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalOrdinaryComplexRestriction s hs)).adjoint.coact
        (centralRegularComplexSplit s hs) =
      centralRegularComplexSplit s hs ⊗ₜ[ℂ] (1 : B) := by
  change TensorProduct.map LinearMap.id
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toLinearMap
      ((compactOriginalAdjoint n).coact (centralRegularComplexSplit s hs)) = _
  apply (originalAdjoint_specialize_fixed_iff n
    (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom
    (centralRegularComplexSplit s hs)).mpr
  rw [← centralOriginalOrdinaryComplexGenericMatrix_restriction,
    centralOriginalOrdinaryComplexSplit_matrix]
  exact centralOriginalOrdinaryComplexGenericMatrix_commute_split s hs

/-- The full compact stabilizer quotient satisfies the exact adjoint
fixing equations of the selected split element. -/
theorem centralOriginalOrdinaryVectorFixingIdeal_le_kernel :
    OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        (centralRegularComplexSplit s hs) ≤
      RingHom.ker
        (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toRingHom := by
  change originalAdjointStabilizerIdeal n (centralRegularComplexSplit s hs) ≤
    RingHom.ker
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toRingHom
  apply (originalAdjointStabilizerIdeal_le_ker_iff n
    (centralRegularComplexSplit s hs)
    (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom).mpr
  exact centralOriginalOrdinaryAdjoint_fixes_split s hs

/-- The original ambient symplectic Lie algebra with the full compact
stabilizer of the central real split element. -/
abbrev centralOriginalOrdinaryAmbientPair : GKCoordinates B g :=
  coordinateRestrictedPair (originalSymplecticCartanPair n).pairCoordinates
    (centralOriginalOrdinaryComplexRestriction s hs)

def centralOriginalOrdinaryCompactPairRestriction :
    GKCoordinates.CompactRestriction
      (originalSymplecticCartanPair n).pairCoordinates
      (centralOriginalOrdinaryAmbientPair s hs) :=
  coordinatePairRestriction (originalSymplecticCartanPair n).pairCoordinates
    (centralOriginalOrdinaryComplexRestriction s hs)

private local instance : IsKilling ℂ g :=
  Langlands.RealCoveringGroups.isKilling_complexification

instance (priority := 100) centralOrdinaryAmbientPresentation :
    (centralOriginalOrdinaryAmbientPair s hs).Presentation := by
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom
      (centralOriginalOrdinaryComplexRestriction_surjective s hs)
  exact ABPTV.compactRestrictionPresentation
    (P := originalSymplecticCartanPair n) (centralOriginalOrdinaryCompactPairRestriction s hs)
    (centralOriginalOrdinaryComplexRestriction_surjective s hs)
    ((splitCompactRealization n).real_quotient_reductive
      (centralOriginalOrdinaryCompactRestriction s hs).hom
      (centralOriginalOrdinaryComplexRestriction_surjective s hs))

abbrev centralOriginalOrdinaryAdjointModule :
    Representations (centralOriginalOrdinaryAmbientPair s hs) :=
  Representations.restrictCompact (centralOriginalOrdinaryCompactPairRestriction s hs)
    (Representations.adjointModule
      (originalSymplecticCartanPair n).pairCoordinates
      (originalSymplecticCartanPair n).preservesBracket
      (originalSymplecticCartanPair n).adjoint_differential)

local notation "Xadj" => centralOriginalOrdinaryAdjointModule s hs

theorem centralOriginalOrdinaryAdjoint_bracket (x y : g) :
    (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact ⁅x, y⁆ =
      (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor B
        (tensorCombine
          ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact x ⊗ₜ[ℂ]
            (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact y)) := by
  letI := (centralOriginalOrdinaryAmbientPair s hs).adjoint
  letI := tensor ℂ B g g
  let F := corestrictTensorHom (centralOriginalOrdinaryComplexRestriction s hs)
    (compactOriginalAdjoint n) (compactOriginalAdjoint n)
    (compactOriginalAdjoint n) (compactOriginalBracketHom n)
  have he := (F.map_coact_apply (x ⊗ₜ[ℂ] y)).symm
  change (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact
      (F.toLinearMap (x ⊗ₜ[ℂ] y)) =
    F.toLinearMap.rTensor B ((tensor ℂ B g g).coact (x ⊗ₜ[ℂ] y)) at he
  change (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact
      ((TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap) (x ⊗ₜ[ℂ] y)) =
    (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor B
      ((tensor ℂ B g g).coact (x ⊗ₜ[ℂ] y)) at he
  rw [tensor_coact, tensorCoact_tmul] at he
  exact he

/-- Adjoint action of the chosen central split element. -/
abbrev centralOriginalOrdinaryGradingAction : Module.End ℂ g :=
  LieAlgebra.ad ℂ g (centralRegularComplexSplit s hs)

theorem centralOriginalOrdinaryGradingAction_coact (x : g) :
    (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact
        (centralOriginalOrdinaryGradingAction s hs x) =
      (centralOriginalOrdinaryGradingAction s hs).rTensor B
        ((centralOriginalOrdinaryAmbientPair s hs).adjoint.coact x) := by
  let d := (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact
  change d ⁅centralRegularComplexSplit s hs, x⁆ = _
  rw [centralOriginalOrdinaryAdjoint_bracket,
    centralOriginalOrdinaryAdjoint_fixes_split]
  generalize d x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    simp only [tensorCombine_tmul_tmul, one_mul, LinearMap.rTensor_tmul]
    rfl
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

end ClassicalFPP.SectionFour
