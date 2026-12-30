import AlgebraicFPP.CompactGramMetric

/-! Weyl invariance for normalized compact coroots. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
open scoped ComplexConjugate
open LieModule
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (h : LieSubalgebra ℂ P.k)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (𝔤)
local notation "σ" => complexificationConjugation g
local notation "W" => Module.Dual ℂ h

variable (hr : ∀ x : h, ∃ y : h, y.val.val = complexificationConjugation g x.val.val)

include hr in
/-- The bracket normalization identifies the coroot with a nonzero
multiple of the Killing dual of its root. -/
theorem gram_coroot (a : W) (c : h) (ha : a c = 2)
    (X Y : P.k) (hb : ⁅X,Y⁆ = c.val) (hx : ∀ T : h, ⁅T.val,X⁆ = a T • X) :
    ∃ z : ℂ, a = z • gram h c := by
  let u := κ X.val Y.val
  have he : gram h c = u • a := by
    apply LinearMap.ext
    intro T
    have hx' : ⁅T.val.val,X.val⁆ = a T • X.val := congrArg Subtype.val (hx T)
    have hb' : ⁅X.val,Y.val⁆ = c.val.val := congrArg Subtype.val hb
    rw [gram_symm,gram_eq,← hb']
    change traceForm ℂ (𝔤) (𝔤) T.val.val ⁅X.val,Y.val⁆ = u * a T
    rw [← traceForm_apply_lie_apply,hx',map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  have hn : u ≠ 0 := by
    intro hz
    have h0 : gram h c = gram h 0 := by rw [he,hz,zero_smul,map_zero]
    have hc := gram_injective h hr h0
    rw [hc,map_zero] at ha
    norm_num at ha
  exact ⟨u⁻¹,by rw [he,inv_smul_smul₀ hn]⟩

theorem metric_reflection (a : W) (c : h) (ha : a c = 2)
    (hc : σ c.val.val = -c.val.val) (hu : ∃ z : ℂ, a = z • gram h c)
    (μ ν : W) :
    metric h hr (μ - μ c • a) (ν - ν c • a) = metric h hr μ ν := by
  let R := fun β : W ↦ β - β c • a
  have he (β : W) : (R β + β) c = 0 := by
    simp only [R,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,ha,smul_eq_mul]
    ring
  have hz (β δ : W) : metric h hr (R β - β) (R δ + δ) = 0 := by
    obtain ⟨z,hz⟩ := hu
    have he' : R β - β = (-(β c) * z) • gram h c := by
      unfold R
      rw [sub_right_comm,sub_self,zero_sub,hz,smul_smul,neg_mul,neg_smul]
    rw [he']
    exact metric_orthogonal h hr c hc _ (he δ) _
  have h₁ := hz μ ν
  have h₂ := hz ν μ
  rw [(metric_symmetric h hr).eq] at h₂
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply] at h₁ h₂
  change metric h hr (R μ) (R ν) = metric h hr μ ν
  linarith only [h₁,h₂]

end ClassicalFPP.CompactFactor
