import AlgebraicFPP.CompactChamber
import AlgebraicFPP.CompactPointAdjoint
import AlgebraicFPP.CartanRootTransport

/-! A change of positive compact Cartan carries the compact half sum to
the new half sum. A positive normalization of the Killing form is immaterial
for the ordering of the Vogan norms. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
namespace ClassicalFPP.CompactWeightData
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 2650

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} {D E : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤

/-- The restriction of the ambient Killing pairing to a compact Cartan
defined over the real form is nondegenerate. -/
theorem killing_ext (hD : D.HasKillingNorm) {H J : D.h}
    (h : ∀ T : D.h, κ H.val.val T.val.val = κ J.val.val T.val.val) : H = J := by
  let v := H-J
  obtain ⟨T,hT⟩ := hD.1 v
  have he : κ v.val.val T.val.val = 0 := by
    change κ (H.val.val-J.val.val) T.val.val = 0
    rw [map_sub (κ),LinearMap.sub_apply,h,sub_self]
  have hz : σ T.val.val = v.val.val := by rw [hT,complexificationConjugation_involutive]
  have eq : T.val.val = 0 := by
    by_contra hn
    have hp := P.cartanHermitianForm_positive _ hn
    rw [P.cartanHermitianForm_compact _ T.val,hz,he,neg_zero,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Subtype.ext
  exact hz.symm.trans (by rw [eq,map_zero]; rfl)

variable (C : CartanTransport D.h E.h)
  (hc : C.Positive D.positiveElement E.positiveElement)
  {k : WithConv (K →ₐ[ℝ] ℝ)} (he : C.F = P.compactAd k)

include hc in
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem push_rho : C.push D.rho = E.rho := by
  classical
  ext x
  simp only [CartanTransport.push_apply,rho,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_equiv C.roots
  · intro a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hc a
  · intro a _
    rfl

include he in
theorem apply_transport (T : D.h) :
    (C.e T).val.val = P.pointAd k T.val.val := by
  rw [C.eq,he,P.compactAd_apply]

include he in
theorem push_killing_norm (hP : P.CompactOrbits)
    (hD : D.HasKillingNorm) (hE : E.HasKillingNorm) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Module.Dual ℂ D.h,
      E.weightForm (C.push μ) (C.push μ) = c * D.weightForm μ μ := by
  obtain ⟨a,ha,hA⟩ := hD.2
  obtain ⟨b,hb,hB⟩ := hE.2
  refine ⟨b/a,div_pos hb ha,fun μ ↦ ?_⟩
  obtain ⟨H,hH,hm⟩ := hA μ
  obtain ⟨J,hJ,hn⟩ := hB (C.push μ)
  have hu : J = C.e H := by
    apply killing_ext hE
    intro T
    obtain ⟨V,rfl⟩ : ∃ V, C.e V = T := C.e.surjective T
    rw [← hJ,CartanTransport.push_apply,LieEquiv.symm_apply_apply,hH,
      apply_transport C he,apply_transport C he,P.pointAd_killing]
  rw [hn,hm,hu,apply_transport C he,hP.real,P.pointAd_killing]
  field_simp

include he hc in
theorem cost_order (hP : P.CompactOrbits) (hD : D.HasKillingNorm) (hE : E.HasKillingNorm)
    (μ ν : Module.Dual ℂ D.h) : E.cost (C.push μ) ≤ E.cost (C.push ν) ↔ D.cost μ ≤ D.cost ν := by
  obtain ⟨c,hc',h⟩ := push_killing_norm C he hP hD hE
  have hcost (a : Module.Dual ℂ D.h) : E.cost (C.push a) = c * D.cost a := by
    have ht : C.push (a + 2 • D.rho) = C.push a + 2 • E.rho := by
      rw [← push_rho C hc]
      rfl
    unfold cost
    rw [← ht,h]
  rw [hcost,hcost,mul_le_mul_iff_right₀ hc']

end ClassicalFPP.CompactWeightData
