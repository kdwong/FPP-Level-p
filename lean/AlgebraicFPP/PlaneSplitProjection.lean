import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitKilling
import ClassicalFPP.OrdinarySplitCharacterFromInvariantProjection
import ClassicalFPP.CartanCompactKillingForm

/-! The split projection and its normalization on the ordered axes. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u


namespace IsFlag
variable {H : ℂ ⊗[ℝ] g} {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {L : GKCoordinates B W} [pL : L.Presentation] {F : NormalizedData P.pairCoordinates L}
    (D : IsFlag P u H F)
local notation "κ" => killingForm ℂ (G)
local notation "q" => F.parabolicData.parabolic
local notation "π" => F.parabolicData.projection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A family of axes and its Killing-dual family in the split centre
of the Levi. -/
structure DualAxes (P : CartanPair A g) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
    (W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)) (ι : Type) [DecidableEq ι] where
  axis : ι → W
  dual : ι → (ℂ ⊗[ℝ] g)
  noncompact : ∀ i, dual i ∈ P.p
  fixed : ∀ i, (compactPair P u).adjoint.coact (dual i) = dual i ⊗ₜ[ℂ] (1:B)
  central : ∀ i, ∀ Z ∈ W, ⁅dual i,Z⁆ = 0
  pairing : ∀ i j, killingForm ℂ (ℂ ⊗[ℝ] g) (dual i) (axis j).val =
    if i = j then 1 else 0

variable (E : DualAxes P u W ι)

def DualAxes.coordinates : (ℂ ⊗[ℝ] g) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i ↦ κ (E.dual i)

theorem DualAxes.onto (x : ι → ℂ) :
    E.coordinates (∑ j, x j • (E.axis j).val) = x := by
  funext i
  rw [map_sum,Finset.sum_apply]
  simp only [DualAxes.coordinates,map_smul,Pi.smul_apply,LinearMap.pi_apply,
    E.pairing,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

include D in
theorem projected (X : q) :
    E.coordinates X.val = E.coordinates (π X).val := by
  funext i
  have hY : ⁅H,E.dual i⁆ = 0 := by
    rw [← lie_skew]
    exact (congrArg Neg.neg (E.central i H (by rw [D.centralizer]; exact lie_self H))).trans neg_zero
  have h := orthogonal_positive hY (D.difference X)
  rw [map_sub,sub_eq_zero] at h
  exact h

/-- All complex parameters on these axes are ordinary parabolic
characters, with trivial compact restriction. -/
def splitData (D : IsFlag P u H F) (E : DualAxes P u W ι) : SplitData F (ι → ℂ) := by
  let t := E.coordinates.comp (q).incl.toLinearMap
  refine splitDataOfInvariantProjection F t ?_ ?_ ?_ ?_
  · intro x
    have h : W ≤ (q) := by
      rw [D.parabolic,D.centralizer]
      exact adjointCentralizer_le_nonnegative H
    exact ⟨⟨_,h (W.toSubmodule.sum_mem
      (fun (i : ι) (_ : i ∈ Finset.univ) ↦ W.toSubmodule.smul_mem (x i) (E.axis i).property))⟩,
      E.onto x⟩
  · intro X Y
    exact funext (fun i ↦ D.zeroBrackets (E.dual i) (E.central i) X Y)
  · intro X
    apply tensor_eq_of_algebraicPoints pL.separates
    intro p
    change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map t LinearMap.id (F.parabolicData.parabolicPair.adjoint.coact X)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.tensorComponent_tmul,LinearMap.comp_id,
      AlgHom.toLinearMap_apply,map_one,one_smul]
    exact funext (fun i ↦ D.fixedAt (E.dual i) (E.fixed i) p X)
  · intro z
    exact funext (fun i ↦ D.compact_orthogonal (E.dual i) (E.noncompact i) z)

theorem split_apply (v : Module.Dual ℂ (ι → ℂ)) (X : q) :
    ((D.splitData E).character v).differential X = v (E.coordinates X.val) :=
  (D.splitData E).differential v X

#print axioms split_apply
end IsFlag
end ClassicalFPP.OrdinaryGrading
