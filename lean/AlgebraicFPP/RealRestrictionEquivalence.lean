import AlgebraicFPP.ComplexificationIdeals
import AlgebraicFPP.IdealDirectProjection
import AlgebraicFPP.SphericalStabilizer

noncomputable section
open scoped TensorProduct ComplexConjugate
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.Complexification

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
local notation "L" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "Ideals" => LieIdeal ℂ (ℂ ⊗[ℝ] g)

variable {J : LieIdeal ℂ (ℂ ⊗[ℝ] g)} (h : IsCompl J (conjugate J))
local notation "e" => RestrictScalars.addEquiv ℝ ℂ J

/-- Projection to one member of a conjugate pair of complementary ideals,
viewed as a homomorphism of real Lie algebras. -/
def realProjection (h : IsCompl J (conjugate J)) : g →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ J where
  toFun x := (e).symm (idealProjection h ((1 : ℂ) ⊗ₜ[ℝ] x))
  map_add' x y := by rw [TensorProduct.tmul_add, map_add, map_add]
  map_smul' a x := by
    change (e).symm (idealProjection h ((1 : ℂ) ⊗ₜ[ℝ] (a • x))) = _
    rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
    have ht : (a : ℂ) ⊗ₜ[ℝ] x = (algebraMap ℝ ℂ a) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
    rw [ht,map_smul,RestrictScalars.addEquiv_symm_map_algebraMap_smul]
    rfl
  map_lie' {x y} := by
    have ht := (idealProjection h).map_lie ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
    rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul] at ht
    exact congrArg (e).symm ht

theorem realProjection_injective : Function.Injective (realProjection h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hx' : idealProjection h ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 :=
    (e).symm.injective (hx.trans (map_zero _).symm)
  have h₂ := (idealProjection_zero h).mp hx'
  have h₁ : (1 : ℂ) ⊗ₜ[ℝ] x ∈ J := by
    rw [mem_conjugate,complexificationConjugation_tmul,map_one] at h₂
    exact h₂
  have hz : (1 : ℂ) ⊗ₜ[ℝ] x ∈ J ⊓ conjugate J := ⟨h₁,h₂⟩
  rw [disjoint_iff.mp h.1, LieSubmodule.mem_bot] at hz
  have hreal := congrArg (fun z ↦ TensorProduct.lid ℝ g (Complex.reLm.rTensor g z)) hz
  simpa using hreal

variable [FiniteDimensional ℝ g] [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem realProjection_surjective : Function.Surjective (realProjection h) := by
  intro w
  let y : J := (e) w
  have hf : σ (y.val + σ y.val) = y.val + σ y.val := by
    rw [map_add,complexificationConjugation_involutive,add_comm]
  obtain ⟨x,hx⟩ := exists_real_lie_element _ hf
  have hσ : σ y.val ∈ conjugate J := by
    rw [mem_conjugate,complexificationConjugation_involutive]
    exact y.property
  refine ⟨x, ?_⟩
  change (e).symm (idealProjection h ((1 : ℂ) ⊗ₜ[ℝ] x)) = w
  rw [hx,map_add,(idealProjection_zero h).mpr hσ,add_zero,idealProjection_left h y.property]
  exact (e).symm_apply_apply w

/-- If the complexification consists of two conjugate simple ideals, the
original real algebra is the restriction of scalars of either ideal. -/
def realEquivalence (h : IsCompl J (conjugate J)) : g ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ J :=
  LieEquiv.ofBijective (realProjection h)
    ⟨realProjection_injective h, realProjection_surjective h⟩

end ClassicalFPP.ABPTV.Complexification
