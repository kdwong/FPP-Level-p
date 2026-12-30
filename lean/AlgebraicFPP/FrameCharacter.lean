import AlgebraicFPP.FrameInvariance

/-! Central characters of modules with a vector and covector fixed
by the compact rotations of the larger zero summand. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace Frame

variable (A : Frame N I J)

local notation "U" => A.large
local notation "V" => A.small
local notation "D" => A.form
local notation "T" => A.grading

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : LieSubalgebra ℝ (Matrix N N ℝ)}

open EnvelopingPowers
variable {g W : Type} [LieRing g] [LieAlgebra ℂ g] [Module ℝ g] [IsScalarTower ℝ ℂ g]
    [AddCommGroup W] [Module ℂ W]
variable (h : A.IsLevi L) (φ : L →ₗ[ℝ] g)

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

variable {E : Type} [AddCommGroup E] [Module ℂ E]
local notation "Env" => UniversalEnvelopingAlgebra ℂ g

/-- The reflection fixes the infinitesimal character if the module has
a vector annihilated by the compact rotations and a linear map which
kills their images but does not vanish on this vector. -/
theorem character_fixed {K : Type} [Fintype K] (b : Module.Basis K ℂ g)
    (hb : ∀ k, b k ∈ LinearMap.range φ)
    (hφ : ∀ X Y, φ ⁅X,Y⁆ = ⁅φ X,φ Y⁆)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    {χ : Subalgebra.center ℂ Env →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ)
    (v : W) (p : W →ₗ[ℂ] E) (hne : p v ≠ 0)
    (hv : ∀ Y hy, d (φ (A.angle h Y hy)) v = 0)
    (hp : ∀ Y hy, ∀ w, p (d (φ (A.angle h Y hy)) w) = 0)
    (hdim : Fintype.card J < Fintype.card I)
    (i : I) (κ : g ≃ₗ⁅ℂ⁆ g) (hk : A.Acts φ i κ) :
    χ.comp (envelopingCenterMapOfLieEquiv κ) = χ := by
  let π := UniversalEnvelopingAlgebra.lift ℂ d
  let F : Env →ₗ[ℂ] E :=
    { toFun := fun u ↦ p (π u v)
      map_add' := by intro u w; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t u
        rw [map_smul,LinearMap.smul_apply,map_smul]
        rfl }
  have hr (Y) (hy) (u : Env) : F (u * ι (φ (A.angle h Y hy))) = 0 := by
    change p (π (u * ι (φ (A.angle h Y hy))) v) = 0
    rw [map_mul,Module.End.mul_apply]
    unfold π
    rw [UniversalEnvelopingAlgebra.lift_ι_apply,hv,map_zero,map_zero]
  have hl (Y) (hy) (u : Env) : F (ι (φ (A.angle h Y hy)) * u) = 0 := by
    change p (π (ι (φ (A.angle h Y hy)) * u) v) = 0
    rw [map_mul,Module.End.mul_apply]
    unfold π
    rw [UniversalEnvelopingAlgebra.lift_ι_apply,hp]
  have hz (z : Subalgebra.center ℂ Env) : F z.val = χ z • p v := by
    change p (UniversalEnvelopingAlgebra.lift ℂ d z.val v) = _
    rw [hχ z v,map_smul]
  apply AlgHom.ext
  intro z
  have he : F (envelopingCenterMapOfLieEquiv κ z).val = F z.val :=
    A.invariant h φ b hb hφ F hr hl hdim i κ hk z.val
  rw [hz,hz,← sub_eq_zero,← sub_smul] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hne)

end Frame
end ClassicalFPP.OrthogonalReflection
