import ClassicalFPP.SectionSixColumnProjection
import ClassicalFPP.SectionSixFilledAxes

/-! The whole tensor of a saturated column in the harmonic realization. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
namespace IntegralDatum
variable {R : IntegralDatum} {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem addPlanes_injective (R : IntegralDatum) : Function.Injective R.addPlanes := by
  have h (S : R.Subset) : (R.addPlanes S).realSubset = S.val := by
    ext i
    simp [Tableau.realSubset, addPlanes, planeAxes, realAxis, plusAxis]
  intro S T he
  exact Subtype.ext ((h S).symm.trans ((congrArg Tableau.realSubset he).trans (h T)))

/-- A vector whose plane weights are saturated is determined by the
one exterior column of real axes. The formula applies to every linear
realization of the tableau tensors. -/
theorem saturated_tensor {y : R.Tableau → U} {H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {v : U}
    (hs : Column.Saturated y H v) (b : R.Tableau → V) (L : R.AxisWedge →ₗ[ℂ] V)
    (hL : ∀ S, b (R.addPlanes S) = L (axisExteriorBasis R.odd.card S)) :
    ∑ t : R.Tableau, H (y t) v • b t = L (R.firstColumn y H v) := by
  let B := axisExteriorBasis (I := Fin R.f) R.odd.card
  have he : ∑ S, H (y (R.addPlanes S)) v • B S = R.firstColumn y H v := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (B.sum_repr (R.firstColumn y H v))
    intro S _
    have hc : B.coord S (R.firstColumn y H v) = H (y (R.addPlanes S)) v :=
      R.realColumn_coord (fun t ↦ H (y t) v) S
    rw [← hc, Basis.coord_apply]
  rw [← he, map_sum]
  symm
  refine Fintype.sum_of_injective R.addPlanes R.addPlanes_injective _ _ ?_ ?_
  · intro t ht
    have h₀ : H (y t) v = 0 := by
      by_contra h
      exact ht ⟨_, R.addPlanes_recovers (hs t h)⟩
    rw [h₀, zero_smul]
  · intro S
    rw [map_smul, hL]

/-- The remaining columns are held fixed while the number of real
vectors in the first column varies. -/
def filledTensor (R : IntegralDatum) (w : W) (n : ℕ) :
    (⋀[ℂ]^n (Fin R.f → ℂ)) →ₗ[ℂ] (⋀[ℂ]^(R.r + n) R.SmallSpace) ⊗[ℂ] W :=
  ((TensorProduct.mk ℂ _ _).flip w).comp (R.fill n)

theorem filledTensor_apply (R : IntegralDatum) (w : W) (n : ℕ)
    (u : ⋀[ℂ]^n (Fin R.f → ℂ)) :
    R.filledTensor w n u = R.fill n u ⊗ₜ[ℂ] w := rfl

theorem filledTensor_injective (R : IntegralDatum) {w : W} (hw : w ≠ 0) (n : ℕ) :
    Function.Injective (R.filledTensor w n) := by
  let q := LinearMap.toSpanSingleton ℂ W w
  have hi : Function.Injective q := smul_left_injective ℂ hw
  obtain ⟨f, hf⟩ := q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hw' : f w = 1 := by
    have h : f ((1 : ℂ) • w) = 1 := LinearMap.congr_fun hf 1
    rwa [one_smul] at h
  intro x y h
  have he := congrArg (LinearMap.tensorComponent f) h
  rw [filledTensor_apply, filledTensor_apply, LinearMap.tensorComponent_tmul,
    LinearMap.tensorComponent_tmul, hw', one_smul, one_smul] at he
  exact R.fill_injective n he

end IntegralDatum
end ClassicalFPP.SectionSix
