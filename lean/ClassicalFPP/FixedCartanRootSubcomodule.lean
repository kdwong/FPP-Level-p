import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.RationalFixedLieAction
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.CartanRootSums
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
  {P : CartanPair A₀ g₀} {K : GKCoordinates B (ℂ ⊗[ℝ] g₀)}
  (r : GKCoordinates.CompactRestriction P.pairCoordinates K)
  (h : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)) [h.IsCartanSubalgebra] (H : h)
  (hH : K.adjoint.coact (H : ℂ ⊗[ℝ] g₀) = (H : ℂ ⊗[ℝ] g₀) ⊗ₜ[ℂ] (1 : B))

local notation "𝔤" => ℂ ⊗[ℝ] g₀

include r in
private theorem restrictedBracket : EnvelopingCoaction.PreservesBracket K.adjoint := by
  let _ := P.adjoint
  have he : K.adjoint = Corestrict (M := 𝔤) r.coordinate.toCoalgHom := by
    apply TauCeti.Comodule.ext
    exact r.adjoint_eq
  rw [he]
  exact corestrict_preserves_bracket P.adjoint P.preservesBracket r.coordinate

/-- The shifted adjoint operator commutes with the stabilizer coaction.
At this point only its coordinate algebra is needed. -/
private def fixedCartanShift (z : ℂ) :
    letI := K.adjoint
    TauCeti.Comodule.Hom ℂ B 𝔤 𝔤 := by
  let _ := K.adjoint
  let L : Module.End ℂ 𝔤 := LieAlgebra.ad ℂ 𝔤 H.val
  have eq (v : 𝔤) : K.adjoint.coact (L v) = L.rTensor B (K.adjoint.coact v) := by
    have e := restrictedBracket r H.val v
    rw [hH] at e
    refine e.trans ?_
    generalize K.adjoint.coact v = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u hi hj => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hi hj
    | tmul x a =>
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul, one_mul]
      rfl
  let F : Module.End ℂ 𝔤 := L - z • (LinearMap.id : Module.End ℂ 𝔤)
  refine ⟨F, LinearMap.ext fun x ↦ ?_⟩
  change F.rTensor B (K.adjoint.coact x) = K.adjoint.coact (F x)
  simp only [F, LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, eq]

def fixedCartanEigenspace (z : ℂ) :
    letI := K.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 :=
  letI := K.adjoint
  RationalComodule.kernel (fixedCartanShift r h H hH z)

theorem fixedCartanEigenspace_toSubmodule (z : ℂ) :
    letI := K.adjoint
    (fixedCartanEigenspace r h H hH z).toSubmodule =
      (LieAlgebra.ad ℂ 𝔤 H.val).eigenspace z := by
  letI := K.adjoint
  ext v
  change v ∈ LinearMap.ker (LieAlgebra.ad ℂ 𝔤 H.val - z • LinearMap.id) ↔ _
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]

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
  have hd : ⁅K.inclusion D, H.val⁆ =
      LinearMap.tensorComponent (tangentFunctional B D) (K.adjoint.coact H.val) := by
    rw [r.adjoint_eq, LinearMap.comp_apply, r.inclusion_eq]
    change ⁅P.inclusion (r.tangent D), H.val⁆ =
      LinearMap.tensorComponent (tangentFunctional B D)
        (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (P.adjoint.coact H.val))
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, r.tangent_eq]
    exact (P.adjoint_differential _ _).symm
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
