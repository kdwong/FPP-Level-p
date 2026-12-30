import AlgebraicFPP.FrameCharacter
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The real Levi as a real form of its complexification. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Classical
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

/-- The image of the real Levi in the given complexification. -/
def realInclusion (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ g) : L →ₗ[ℝ] g :=
  (e.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ L 1)

theorem realInclusion_lie (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ g) (X Y : L) :
    realInclusion e ⁅X,Y⁆ = ⁅realInclusion e X,realInclusion e Y⁆ := by
  change e.toLieHom ((1 : ℂ) ⊗ₜ[ℝ] ⁅X,Y⁆) = ⁅e.toLieHom ((1 : ℂ) ⊗ₜ[ℝ] X),e.toLieHom ((1 : ℂ) ⊗ₜ[ℝ] Y)⁆
  rw [← LieHom.map_lie,LieAlgebra.ExtendScalars.bracket_tmul,mul_one]

variable {E : Type} [AddCommGroup E] [Module ℂ E]
local notation "Env" => UniversalEnvelopingAlgebra ℂ g

/-- The reflected central character of the complexified real centralizer. -/
theorem complexified_character_fixed (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ g)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    {χ : Subalgebra.center ℂ Env →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ)
    (v : W) (p : W →ₗ[ℂ] E) (hne : p v ≠ 0)
    (hv : ∀ Y hy, d (e ((1 : ℂ) ⊗ₜ[ℝ] A.angle h Y hy)) v = 0)
    (hp : ∀ Y hy, ∀ w, p (d (e ((1 : ℂ) ⊗ₜ[ℝ] A.angle h Y hy)) w) = 0)
    (hdim : Fintype.card J < Fintype.card I)
    (i : I) (κ : g ≃ₗ⁅ℂ⁆ g) (hk : A.Acts (realInclusion e) i κ) :
    χ.comp (envelopingCenterMapOfLieEquiv κ) = χ := by
  let b := Module.finBasis ℝ L
  let c := (b.baseChange ℂ).map e.toLinearEquiv
  have hb (k) : c k ∈ LinearMap.range (realInclusion e) := by
    refine ⟨b k,?_⟩
    rw [show c = (b.baseChange ℂ).map e.toLinearEquiv from rfl,
      Module.Basis.map_apply,Module.Basis.baseChange_apply]
    rfl
  exact A.character_fixed h (realInclusion e) c hb (realInclusion_lie e)
    d hχ v p hne hv hp hdim i κ hk

end Frame
end ClassicalFPP.OrthogonalReflection
