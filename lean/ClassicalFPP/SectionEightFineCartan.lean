import ClassicalFPP.SectionEightFineRealization
import ClassicalFPP.SectionEightFullCartan

/-! The compact diagonal basis corresponding to the isotropic coordinates of the fine Levi. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates

def fineCompact : Module.Basis (Fin n) ℂ D.h :=
  (Module.Basis.ofEquivFun C.coords).unitsSMul (fun i ↦ if 0 ≤ S.val i then 1 else -1)

def fineBasis : Module.Basis (Fin n) ℂ Q.C.h :=
  (C.fineCompact S).map
    (show D.h ≃ₗ[ℂ] Q.C.h from
      { V.includeCompact with
        invFun := V.projectCompact
        left_inv := C.project_include V
        right_inv := C.include_project V })

theorem fineBasis_apply (i : Fin n) :
    C.fineBasis V S i = V.includeCompact (C.fineCompact S i) := rfl

theorem fineCompact_apply (i : Fin n) :
    C.fineCompact S i = (S.orientation i : ℂ) • C.coords.symm (Pi.single i 1) := by
  by_cases h : 0 ≤ S.val i <;>
    simp [fineCompact,Module.Basis.unitsSMul_apply,Module.Basis.coe_ofEquivFun,
      Sites.orientation,h]

theorem fineCompact_repr (ξ : Module.Dual ℂ D.h) (i : Fin n) :
    ξ (C.fineCompact S i) = (S.orientation i : ℂ) * C.basis.repr ξ i := by
  rw [fineCompact_apply,map_smul,smul_eq_mul]
  simp only [basis,Module.Basis.dualBasis_repr,Module.Basis.coe_ofEquivFun]

theorem fineBasis_repr (ν : Module.Dual ℂ Q.C.h) (i : Fin n) :
    (C.fineBasis V S).dualBasis.repr ν i =
      (S.orientation i : ℂ) * C.basis.repr (ν.comp V.includeCompact) i := by
  rw [Module.Basis.dualBasis_repr,C.fineBasis_apply]
  exact C.fineCompact_repr S (ν.comp V.includeCompact) i

theorem fine_matrix_diagonal (H : Q.C.h) :
    (C.fineRealization V S hg).matrix ((ι₀) H) =
      diagonal (fun i ↦ diagonalEntries (C.fullCoords V H) ((j₀) i)) := by
  ext i k
  change (C.phi H.val).val ((j₀) i) ((j₀) k) = _
  rw [C.full_diag V H]
  simp only [Matrix.diagonal_apply,S.fineAxis_injective.eq_iff]

theorem fine_cartan_diagonal (H : Q.C.h) :
    ((C.fineRealization V S hg).matrix ((ι₀) H)).IsDiag := by
  rw [C.fine_matrix_diagonal V S hg]
  exact Matrix.isDiag_diagonal _

theorem fine_cartan_single (i : Fin n) :
    (C.fineRealization V S hg).matrix ((ι₀) (C.fineBasis V S i)) = Matrix.single i i 1 := by
  rw [C.fine_matrix_diagonal V S hg,C.fineBasis_apply]
  have he : C.fullCoords V (V.includeCompact (C.fineCompact S i)) =
      C.coords (C.fineCompact S i) :=
    congrArg C.coords (C.project_include V _)
  rw [he,C.fineCompact_apply,map_smul,C.coords.apply_symm_apply]
  ext b c
  by_cases h : i = b
  · subst b
    by_cases e : 0 ≤ S.val i <;>
      simp [Matrix.single_apply,Matrix.diagonal_apply,Sites.fineAxis,
        diagonalEntries,Sites.orientation,e]
  by_cases e : 0 ≤ S.val b <;>
    simp [Matrix.single_apply,Matrix.diagonal_apply,Sites.fineAxis,diagonalEntries,h,Ne.symm h,e]

end StarCoordinates

end ClassicalFPP.SectionEight
