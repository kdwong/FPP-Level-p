import AlgebraicFPP.JointIntegralWeights
import SharedGK.Modules.Basic
import AlgebraicFPP.LaurentEigenfunction
import AlgebraicFPP.LaurentAlgebraicPoints
import AlgebraicFPP.AmbientFiniteAction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials


open private ClassicalFPP.ABPTV.InvariantDifferentials.derivative_coefficient from AlgebraicFPP.AmbientFiniteAction
open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups

variable {A C V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  {j : AlgebraicGroupLieAlgebra ℂ (DiagonalLaurentCoordinate I) →
    AlgebraicGroupLieAlgebra ℂ A}

open private ClassicalFPP.ABPTV.InvariantDifferentials.derivative_coefficient from AlgebraicFPP.AmbientFiniteAction

def torusDifferential (H : I → AlgebraicGroupLieAlgebra ℂ A)
    (D : AlgebraicGroupLieAlgebra ℂ T) : AlgebraicGroupLieAlgebra ℂ A :=
  ∑ i, torusCoordinates D i • H i

theorem torusDifferential_basis (H : I → AlgebraicGroupLieAlgebra ℂ A) (i : I) :
    torusDifferential H (diagonalLaurentTangent i) = H i := by
  simp [torusDifferential, torusCoordinates_tangent]

variable [TauCeti.Comodule ℂ C V]

theorem matching_of_joint_weights (r : C →ₐc[ℂ] A)
    (H : I → AlgebraicGroupLieAlgebra ℂ A) (φ : Module.Dual ℂ V)
    (hs : Submodule.span ℂ (jointWeights
      (fun i ↦ lieAction (B := C) V (coordinateTangentMap r (H i)))) = ⊤)
    (v : V) : ∃ y, Matches (torusDifferential H) (r (matrixCoefficient (C := C) φ v)) y := by
  let F := matrixCoefficientLinear (C := C) φ
  let f := r.toAlgHom.toLinearMap.comp F
  apply matching_of_integral_span f _ v
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro w ⟨m,hm⟩
  refine ⟨m,fun D ↦ ?_⟩
  have hd : lieAction (B := C) V (coordinateTangentMap r (torusDifferential H D)) w =
      (∑ i, (m i : ℂ) * torusCoordinates D i) • w := by
    simp only [torusDifferential,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      hm,smul_smul,Finset.sum_smul,mul_comm]
  change (torusDifferential H D).val (r (matrixCoefficient (C := C) φ w)) = _
  rw [← coordinate_derivation,ClassicalFPP.ABPTV.InvariantDifferentials.derivative_coefficient,hd]
  change f (_ • w) = _
  rw [map_smul]

/-- Integration of a family of axes of a subgroup from integral spectra
in the ambient finite-dimensional representations. -/
theorem restrict_to_torus (r : C →ₐc[ℂ] A) (hr : Function.Surjective r)
    (H : I → AlgebraicGroupLieAlgebra ℂ A)
    (h : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [TauCeti.Comodule ℂ C W], Submodule.span ℂ (jointWeights
      (fun i ↦ lieAction (B := C) W (coordinateTangentMap r (H i)))) = ⊤) :
    ∃ s : A →ₐc[ℂ] T, ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) = H i := by
  letI := torus_tangent_finite (I := I)
  suffices ∀ a, ∃ b, Matches (torusDifferential H) a b by
    obtain ⟨s,hs⟩ := bialgebra_map torus_separates torus_connected this
    exact ⟨s,fun i ↦ (hs _).trans (torusDifferential_basis H i)⟩
  intro a
  obtain ⟨x,rfl⟩ := hr a
  obtain ⟨S,hS,hx⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := ℂ) x
  letI : Module.Finite ℂ S.toSubmodule := hS
  let N := S.toRegularSubcomodule
  letI : Module.Finite ℂ N := S.toRegularSubcomodule_finite
  let v : N := ⟨x,hx⟩
  let φ := (Coalgebra.counit (R := ℂ) (A := C)).comp (SMulMemClass.subtype N)
  have hv := matching_of_joint_weights r H φ (h N) v
  unfold φ at hv
  rw [matrixCoefficient_counit_comp_subtype N] at hv
  exact hv

end InvariantDifferentials
end ABPTV
end ClassicalFPP
