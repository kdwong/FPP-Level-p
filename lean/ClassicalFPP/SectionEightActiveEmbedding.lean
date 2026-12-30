import ClassicalFPP.SectionEightActiveGenerators
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightSplitParabolic

/-! The projection and compact rotations in the original algebraic pair. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta

theorem defining_skew (X : 𝔤) : Active.Skew (C.defining X) := by
  apply skew_of_entries
  intro i j
  have he := (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp (C.phi X).property i j
  rcases i with i|i <;> rcases j with j|j <;> exact neg_eq_iff_eq_neg.mp he.symm

theorem matrix_of_skew (X : G) (h : Active.Skew X) :
    X ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n))) := by
  apply (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mpr
  unfold Active.Skew at h
  conv_lhs at h => rw [← Matrix.fromBlocks_toBlocks X,exchange_blocks]
  intro i j
  have he := congrFun (congrFun h j) i
  rcases i with i|i <;> rcases j with j|j <;> exact he

theorem defining_theta (X : 𝔤) :
    C.defining (θ X) = signs (Fin n) * C.defining X * signs (Fin n) := by
  change (C.phi (θ X)).val = signs (Fin n) * (C.phi X).val * signs (Fin n)
  rw [C.theta]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks (C.phi X).val,signs_blocks]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [matrixTheta,rowSign,side] <;> rfl

variable (F : Frame (Fin n))

/-- Action on the positive eigenspace of the two active planes,
expressed as a linear map on the whole Lie algebra. -/
def project : (𝔤) →ₗ[ℂ] Block := F.project.comp C.defining.toLinearMap

theorem project_apply (X : 𝔤) : C.project F X = F.project (C.defining X) := rfl

/-- The compact tangent vector with rotation $D_i$ on the active four-space. -/
def rotation (i : Fin 4) : P.k := by
  let Y := F.compact (turn i)
  let X := C.phi.symm ⟨Y,matrix_of_skew Y (F.compact_skew _)⟩
  have he : C.defining X = Y := congrArg Subtype.val (C.phi.apply_symm_apply _)
  refine ⟨X,?_⟩
  rw [cartan_compact_iff_complexTheta_fixed]
  apply C.defining_injective
  rw [C.defining_theta,he]
  exact F.compact_fixed _

theorem defining_rotation (i : Fin 4) :
    C.defining (C.rotation F i).val = F.compact (turn i) :=
  congrArg Subtype.val (C.phi.apply_symm_apply _)

theorem project_rotation (i : Fin 4) : C.project F (C.rotation F i).val = turn i := by
  rw [C.project_apply,C.defining_rotation,F.project_turn]

/-- The compact tangent acts by commutator after projection, even on
elements that do not preserve the four-space. -/
theorem project_rotation_lie (i : Fin 4) (X : 𝔤) :
    C.project F ⁅(C.rotation F i).val,X⁆ =
      turn i * C.project F X - C.project F X * turn i := by
  rw [C.project_apply,C.project_apply,LieHom.map_lie,C.defining_rotation,Ring.lie_def]
  exact F.turn_commutator i _

end ClassicalFPP.SectionEight.StarCoordinates
