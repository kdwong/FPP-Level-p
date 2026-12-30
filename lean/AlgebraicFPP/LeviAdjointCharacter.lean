import AlgebraicFPP.HermitianCenter
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter

/-! The adjoint on the ambient centre descends to the Levi
projection. The two congruences use opposite nilradicals. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP.ParabolicPBW
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
local notation "adj" => complexEnvelopingAdjoint g
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

open private adjoint_levi_range adjoint_radicalRightIdeal projection_kills_oppositeRadicalLeftIdeal
  from ClassicalFPP.ParabolicCentralProjection

theorem centralProjection_adjoint (z : Subalgebra.center ℂ (U 𝔤)) :
    j (centralProjection Q (centralAdjoint z)).val = adj (j (centralProjection Q z).val) := by
  obtain ⟨v,hv⟩ := adjoint_levi_range Q (centralProjection Q z).val
  have h := projection_kills_oppositeRadicalLeftIdeal Q
    (adjoint_radicalRightIdeal Q (central_projection_congruence Q z))
  rw [centralProjection_coe] at hv
  rw [sub_eq_add_neg,complexEnvelopingAdjoint_add,complexEnvelopingAdjoint_neg,
    ←sub_eq_add_neg,←hv,map_sub,envelopingProjection_levi_inclusion,sub_eq_zero] at h
  exact (congrArg (fun w ↦ j w) h).trans hv

variable (d : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
  (hb : ∀ x : Q.l, ∀ v w, b (d x v) w = b v (-d (Q.leviConjugation x) w))

include hb in
theorem levi_enveloping_adjoint (u : U Q.l) :
    ∃ u' : U Q.l, j u' = adj (j u) ∧
      ∀ v w, b (lift ℂ d u v) w = b v (lift ℂ d u' w) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    refine ⟨ι₀ (-(Q.leviConjugation x)),?_,?_⟩
    · rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,TauCeti.UniversalEnvelopingAlgebra.map_ι,
        complexEnvelopingAdjoint_ι, map_neg, map_neg]
      rfl
    intro v w
    rw [lift_ι_apply,lift_ι_apply,map_neg]
    exact hb x v w
  | algebraMap c =>
    refine ⟨algebraMap ℂ (U Q.l) (star c),?_,?_⟩
    · rw [(j).commutes,(j).commutes,complexEnvelopingAdjoint_algebraMap]
      rfl
    intro v w
    rw [AlgHom.commutes,AlgHom.commutes]
    change b (c • v) w = b v (star c • w)
    rw [map_smulₛₗ,LinearMap.smul_apply,map_smul]
    rfl
  | add a c ha hc =>
    obtain ⟨x,hx,hxb⟩ := ha
    obtain ⟨y,hy,hyb⟩ := hc
    refine ⟨x+y,by rw [map_add,map_add,complexEnvelopingAdjoint_add,hx,hy],?_⟩
    intro v w
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,LinearMap.add_apply,
      hxb,hyb,map_add]
  | mul a c ha hc =>
    obtain ⟨x,hx,hxb⟩ := ha
    obtain ⟨y,hy,hyb⟩ := hc
    refine ⟨y*x,by rw [map_mul,map_mul,complexEnvelopingAdjoint_mul,hx,hy],?_⟩
    intro v w
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hxb,hyb]

include hb in
theorem projected_adjoint_character [Nontrivial V] (hnd : b.Nondegenerate)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter d χ) (z : Subalgebra.center ℂ (U 𝔤)) :
    χ (centralProjection Q (centralAdjoint z)) = conj (χ (centralProjection Q z)) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,hw⟩ : ∃ w, b v w ≠ 0 := by
    by_contra! h
    exact hv (hnd.1 v h)
  obtain ⟨u,hu,he⟩ := levi_enveloping_adjoint Q d b hb (centralProjection Q z).val
  rw [← centralProjection_adjoint] at hu
  have hu' := congrArg Q.envelopingProjection hu
  rw [envelopingProjection_levi_inclusion,envelopingProjection_levi_inclusion] at hu'
  subst u
  have h := he v w
  rw [hχ _ v,hχ _ w,map_smulₛₗ,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact mul_right_cancel₀ hw h.symm

end ClassicalFPP.ParabolicPBW
