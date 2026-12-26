import ClassicalFPP.RationalFixedLieAction
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.RootGradedLeviProjectionProperties
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! Root subspaces for any rational compact restriction fixing a Cartan element. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {K : PairCoordinates B (ℂ ⊗[ℝ] g₀)}
  (r : PairCoordinates.CompactRestriction P.pairCoordinates K)
  (h : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)) [h.IsCartanSubalgebra] (H : h)
  (hH : K.adjoint.coact (H : ℂ ⊗[ℝ] g₀) = (H : ℂ ⊗[ℝ] g₀) ⊗ₜ[ℂ] (1 : B))

private def fixedCartanAdjointModule : GKModule K := by
  let X := GKModule.restrictCompact r
    (GKModule.adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
  have he : X.coaction = K.adjoint := by
    apply TauCeti.Comodule.ext
    exact r.adjoint_eq.symm
  exact { X with
    coaction := K.adjoint
    compatible := by
      refine (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
      · exact by rw [← he]; exact X.differential
      · let cov (c : TauCeti.Comodule ℂ B X.V) : Prop :=
          letI := K.adjoint
          letI := c
          letI := TauCeti.Comodule.tensor ℂ B (ℂ ⊗[ℝ] g₀) X.V
          ∃ f : TauCeti.Comodule.Hom ℂ B ((ℂ ⊗[ℝ] g₀) ⊗[ℂ] X.V) X.V,
            f.toLinearMap = TensorProduct.lift X.action.toLinearMap
        exact (congrArg cov he).mp X.covariance }

def fixedCartanEigenspace (z : ℂ) :
    letI := K.adjoint
    TauCeti.Subcomodule ℂ B (ℂ ⊗[ℝ] g₀) :=
  OrdinaryInduction.fixedActionEigenspace (fixedCartanAdjointModule r) H.val hH z

theorem fixedCartanEigenspace_toSubmodule (z : ℂ) :
    letI := K.adjoint
    (fixedCartanEigenspace r h H hH z).toSubmodule =
      (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) H.val).eigenspace z := by
  letI := K.adjoint
  ext v
  exact (OrdinaryInduction.mem_fixedActionEigenspace
    (fixedCartanAdjointModule r) H.val hH z v).trans Module.End.mem_eigenspace_iff.symm

/-- A sum of grading eigenspaces is rationally invariant under the full
compact restriction, including any disconnected components. -/
def fixedCartanGradingPart (S : Set ℂ) :
    letI := K.adjoint
    TauCeti.Subcomodule ℂ B (ℂ ⊗[ℝ] g₀) :=
  letI := K.adjoint
  ⨆ z ∈ S, fixedCartanEigenspace r h H hH z

theorem fixedCartanGradingPart_toSubmodule (S : Set ℂ) :
    letI := K.adjoint
    (fixedCartanGradingPart r h H hH S).toSubmodule =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : a H ∈ S),
        (rootSpace h (a : h → ℂ)).toSubmodule := by
  letI := K.adjoint
  simp only [fixedCartanGradingPart, TauCeti.Subcomodule.iSup_toSubmodule,
    fixedCartanEigenspace_toSubmodule, cartan_ad_eigenspace_eq_rootSum h H]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    exact le_iSup_of_le (a H) (le_iSup_of_le ha
      (le_iSup (fun b : {b : Module.Dual ℂ h // b H = a H} ↦
        (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a, rfl⟩))

/-- The rational subrepresentation on a prescribed sum of root spaces. -/
def fixedCartanRootSubcomodule (L : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)) (S : Set ℂ)
    (hL : L.toSubmodule = ⨆ a : Module.Dual ℂ h, ⨆ (_ : a H ∈ S),
      (rootSpace h (a : h → ℂ)).toSubmodule) :
    letI := K.adjoint
    TauCeti.Subcomodule ℂ B (ℂ ⊗[ℝ] g₀) := by
  letI := K.adjoint
  let N := fixedCartanGradingPart r h H hH S
  have hN : N.toSubmodule = L.toSubmodule :=
    (fixedCartanGradingPart_toSubmodule r h H hH S).trans hL.symm
  refine TauCeti.Subcomodule.ofSubmodule L.toSubmodule ?_
  rw [← hN]
  exact fun _ hx ↦ N.coact_mem hx

include r hH in
/-- The tangent algebra of a rational compact restriction fixing a
Cartan element lies in the zero-grade Levi. -/
theorem fixedCartan_inclusion_mem_zeroRealRoot
    (D : AlgebraicGroupLieAlgebra ℂ B) : K.inclusion D ∈ zeroRealRootSubalgebra h H := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hd := LinearMap.congr_fun ((fixedCartanAdjointModule r).differential D) H.val
  change ⁅K.inclusion D, H.val⁆ =
    LinearMap.tensorComponent (tangentFunctional B D) (K.adjoint.coact H.val) at hd
  have hz : ⁅K.inclusion D, H.val⁆ = 0 := by
    rw [hH] at hd
    change ⁅K.inclusion D, H.val⁆ = tangentFunctional B D 1 • H.val at hd
    simpa only [h1, zero_smul] using hd
  have he : K.inclusion D ∈ (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) H.val).eigenspace 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H.val, K.inclusion D⁆ = (0 : ℂ) • K.inclusion D
    rw [← lie_skew, hz, neg_zero, zero_smul]
  have hle : (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) H.val).eigenspace 0 ≤
      (zeroRealRootSubalgebra h H).toSubmodule := by
    rw [cartan_ad_eigenspace_eq_rootSum h H, zeroRealRootSubalgebra_toSubmodule]
    refine iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (by rw [a.property]; rfl) le_rfl)
  exact hle he

end ClassicalFPP
