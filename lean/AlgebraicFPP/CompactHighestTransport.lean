import AlgebraicFPP.CompactPointAdjoint
import AlgebraicFPP.CartanRootTransport
import ClassicalFPP.RationalCompactGKModule

/-! Conjugation of a highest vector by a real compact point. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
namespace ClassicalFPP
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} {D E : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)

theorem CartanPair.tangent_compactAd (P : CartanPair K g) (k : K₀) (X : P.k) :
    P.compactTangentEquiv (P.compactAd k X) =
      conjugateTangent (complexPointHom K k) (P.compactTangentEquiv X) := by
  apply P.injective_inclusion
  rw [P.compactTangentEquiv_inclusion,P.compactAd_apply,P.pointAd_apply]
  have h := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (complexPointHom K k) (P.compactTangentEquiv X)
  change atPoint (complexPointHom K k).ofConv P.adjoint (P.inclusion (P.compactTangentEquiv X)) =
    P.inclusion (conjugateTangent (complexPointHom K k) (P.compactTangentEquiv X)) at h
  rwa [P.compactTangentEquiv_inclusion] at h

theorem CartanPair.compactAd_symm (P : CartanPair K g) (k : K₀) :
    (P.compactAd k).symm = P.compactAd k⁻¹ := by
  ext x : 1
  exact Subtype.ext ((P.compactAd_inv k x).trans (P.compactAd_apply k⁻¹ x).symm)

namespace CompactWeightData

variable (C : CartanTransport D.h E.h) {k : WithConv (K →ₐ[ℝ] ℝ)} (he : C.F = P.compactAd k)
  (hc : C.Positive D.positiveElement E.positiveElement)

include he hc in
theorem highest_push {τ : CompactType K} {μ : Module.Dual ℂ D.h} (hm : D.IsHighestWeight τ μ) :
    E.IsHighestWeight τ (C.push μ) := by
  letI := τ.action
  let p := complexPointHom K k
  let F := atPoint p.ofConv τ.action
  let T := fun x : P.k ↦ lieAction (B := ℂ ⊗[ℝ] K) (Fin τ.dim → ℂ) (P.compactTangentEquiv x)
  have eq (x : P.k) (v : Fin τ.dim → ℂ) : T (C.F x) (F v) = F (T x v) := by
    dsimp only [T]
    rw [he,P.tangent_compactAd]
    exact lieAction_conjugate_atPoint τ.action p _ _
  obtain ⟨v,hv,hw,hn⟩ := hm
  change ∀ H : D.h, T H.val v = μ H • v at hw
  change ∀ X : positiveRootSubalgebra D.h D.positiveElement, T X.val v = 0 at hn
  refine ⟨F v,?_,?_,?_⟩
  · intro hz
    have hi : atPoint (p⁻¹).ofConv τ.action (F v) = v := by
      unfold F
      rw [← atPoint_convMul τ.action p⁻¹ p,inv_mul_cancel,atPoint_convOne]
    rw [hz,map_zero] at hi
    exact hv hi.symm
  · intro H
    change T H.val (F v) = C.push μ H • F v
    obtain ⟨Y,rfl⟩ : ∃ Y, C.e Y = H := C.e.surjective H
    rw [C.eq,eq,hw,map_smul,CartanTransport.push_apply,LieEquiv.symm_apply_apply]
  · intro X
    change T X.val (F v) = 0
    have hX := C.symm.map_positive hc.symm X.property
    have hh := eq (C.F.symm X.val) v
    rw [LieEquiv.apply_symm_apply] at hh
    exact hh.trans ((congrArg F (hn ⟨_,hX⟩)).trans (map_zero _))

include he hc in
theorem highest_iff (τ : CompactType K) (μ : Module.Dual ℂ D.h) :
    D.IsHighestWeight τ μ ↔ E.IsHighestWeight τ (C.push μ) := by
  refine ⟨highest_push C he hc,fun h ↦ ?_⟩
  have he' : C.symm.F = P.compactAd k⁻¹ := by
    change C.F.symm = _
    rw [he,P.compactAd_symm]
  have h' := highest_push (D := E) (E := D) C.symm he' hc.symm h
  rwa [C.push_symm] at h'

end CompactWeightData
end ClassicalFPP
