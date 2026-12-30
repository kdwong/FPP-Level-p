import SharedGK.Modules.Basic
import AlgebraicFPP.PositiveSquareRoot
import AlgebraicFPP.TransportCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanProductPositiveSpectrum

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CartanPair

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]

variable [IsSemisimple ℝ g]

/-- The square root of the product of the Cartan involutions
conjugates the second involution to the first one. -/
theorem conjugate_cartan_involutions (θ τ : g ≃ₗ⁅ℝ⁆ g)
    (hθ : IsCartanInvolution θ) (hτ : IsCartanInvolution τ) :
    ∃ S : g ≃ₗ⁅ℝ⁆ g, ∀ x, S (τ x) = θ (S x) := by
  obtain ⟨b,c,hp,he⟩ := exists_positive_eigenbasis_cartanProduct θ τ hθ hτ
  let T := τ.trans θ
  obtain ⟨S,hS⟩ := positive_square_root T b c hp he
  have h : S.toLinearMap.comp τ.toLinearMap = θ.toLinearMap.comp S.toLinearMap := by
    apply b.ext
    intro i
    have ht : τ (b i) = c i • θ (b i) := by
      have hh := congrArg θ (he i)
      rwa [hθ.1, map_smul] at hh
    have hu : T (τ (b i)) = (c i)⁻¹ • τ (b i) := by
      change θ (τ (τ (b i))) = _
      rw [hτ.1,ht,inv_smul_smul₀ (hp i).ne']
    change S (τ (b i)) = θ (S (b i))
    rw [hS _ _ hu, hS _ _ (he i), map_smul, Real.sqrt_inv, ht, smul_smul]
    have hs := Real.mul_self_sqrt (hp i).le
    have hx : (√(c i))⁻¹ * c i = √(c i) :=
      (congrArg ((√(c i))⁻¹ * ·) hs.symm).trans
        (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hp i)).ne' _)
    rw [hx]
  exact ⟨S, LinearMap.congr_fun h⟩

theorem exists_intertwining_equiv
    {h : Type} [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
    (e : g ≃ₗ⁅ℝ⁆ h) (θ : g ≃ₗ⁅ℝ⁆ g) (τ : h ≃ₗ⁅ℝ⁆ h)
    (hθ : IsCartanInvolution θ) (hτ : IsCartanInvolution τ) :
    ∃ f : g ≃ₗ⁅ℝ⁆ h, ∀ x, f (θ x) = τ (f x) := by
  obtain ⟨S,hS⟩ := conjugate_cartan_involutions _ θ (conjugateTheta_cartan e τ hτ) hθ
  refine ⟨S.trans e, fun x ↦ ?_⟩
  exact (congrArg e (hS x)).trans (conjugateTheta_apply e τ (S x))

end ClassicalFPP.CartanPair
