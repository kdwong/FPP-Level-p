import AlgebraicFPP.CompactCartanRoots
import AlgebraicFPP.RestrictedKillingForm

/-! Orthogonal projection to a compact Cartan contained in a full Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option maxHeartbeats 520000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤
local notation "W" => Module.Dual ℂ D.h

local notation "θ" => complexificationLieEquiv P.theta

def includeInCartan (C : PositiveCartan (ℂ ⊗[ℝ] g)) (h : ∀ T : D.h, T.val.val ∈ C.h) : D.h →ₗ[ℂ] C.h where
  toFun T := ⟨T.val.val,h T⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem average_mem_compact (P : CartanPair K g) (X : 𝔤) :
    (1 / 2 : ℂ) • (X + complexificationLieEquiv P.theta X) ∈ P.k := by
  have he : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp he
  rw [map_add,P.complexificationTheta_fixed hu,P.complexificationTheta_neg hv,
    add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ u,smul_smul]
  norm_num
  exact hu

/-- Restriction of the Cartan projection to a full Cartan containing
the compact Cartan. The compact component centralizes a regular element,
so it belongs to the given compact Cartan. -/
def projectToCartan (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hD : D.HasKillingNorm) (h : ∀ T : D.h, T.val.val ∈ C.h) :
    C.h →ₗ[ℂ] D.h := by
  let R : C.h →ₗ[ℂ] P.k := {
    toFun T := ⟨(1 / 2 : ℂ) • (T.val + θ T.val),average_mem_compact P T.val⟩
    map_add' T S := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • ((T.val + S.val) + θ (T.val + S.val)) = _
      rw [map_add,add_add_add_comm,smul_add]
      rfl
    map_smul' c T := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • (c • T.val + θ (c • T.val)) = _
      rw [map_smul,← smul_add,smul_comm]
      rfl }
  refine R.codRestrict D.h.toSubmodule fun T ↦ ?_
  have hreg (a : D.h.root) : a.val D.positiveElement ≠ 0 :=
    fun he ↦ D.regular a (by rw [he,Complex.zero_re])
  apply (D.centralizer hD D.positiveElement hreg (R T)).mpr
  apply Subtype.ext
  let H := D.positiveElement.val.val
  have hc : ⁅H,T.val⁆ = 0 :=
    congrArg Subtype.val (LieModule.IsTrivial.trivial (D.includeInCartan C h D.positiveElement) T)
  have ht : ⁅H,θ T.val⁆ = 0 := by
    have he := congrArg (θ) hc
    have hθ : θ H = H := P.complexificationTheta_fixed D.positiveElement.val.property
    rw [LieEquiv.map_lie,map_zero,hθ] at he
    exact he
  let f := ad ℂ 𝔤 H
  change f T.val = 0 at hc
  change f (θ T.val) = 0 at ht
  change f ((1 / 2 : ℂ) • (T.val + θ T.val)) = 0
  rw [map_smul,map_add,hc,ht,add_zero,smul_zero]

theorem projectToCartan_apply (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hD : D.HasKillingNorm) (h : ∀ T : D.h, T.val.val ∈ C.h)
    (T : C.h) : (D.projectToCartan C hD h T).val.val =
      (1 / 2 : ℂ) • (T.val + P.theta.toLinearMap.baseChange ℂ T.val) := rfl

end ClassicalFPP.CompactWeightData
