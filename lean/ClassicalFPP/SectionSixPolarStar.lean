import ClassicalFPP.SectionSixTableauBasis
import ClassicalFPP.TopExteriorDeterminant
import ClassicalFPP.ExteriorVolumeDuality
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! The invariant operator on a middle exterior power defined by the polar form. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V] {n : ℕ}

def polarPair (Q : LinearMap.BilinForm ℂ V) (n : ℕ) :
    LinearMap.BilinForm ℂ (⋀[ℂ]^n V) :=
  ((exteriorPower.pairingDual ℂ V n).comp (exteriorPower.map n Q)).flip

theorem polarPair_invariant (Q : LinearMap.BilinForm ℂ V) (f : Module.End ℂ V)
    (hf : ∀ x y, Q (f x) (f y) = Q x y) (x y : ⋀[ℂ]^n V) :
    polarPair Q n (exteriorPower.map n f x) (exteriorPower.map n f y) = polarPair Q n x y := by
  have he : LinearMap.compl₂ (LinearMap.comp (polarPair Q n) (exteriorPower.map n f))
      (exteriorPower.map n f) =
      polarPair Q n := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    simp only [LinearMap.compAlternatingMap_apply]
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [polarPair, LinearMap.compAlternatingMap_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply, hf]
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

variable [FiniteDimensional ℂ V]
  (Q : LinearMap.BilinForm ℂ V) (hm : finrank ℂ V = n + n)
  (ω : Dual ℂ (⋀[ℂ]^(n+n) V)) (hω : ω ≠ 0)

/-- The inverse Hodge operator, characterized by exterior multiplication
against the second argument of the induced bilinear form. -/
def polarStar : Module.End ℂ (⋀[ℂ]^n V) :=
  (exteriorVolumeDuality hm ω hω).symm.toLinearMap.comp (polarPair Q n)

theorem polarStar_apply (x y : ⋀[ℂ]^n V) :
    ω (wedgeProduct (polarStar Q hm ω hω x) y) = polarPair Q n x y :=
  LinearMap.congr_fun ((exteriorVolumeDuality hm ω hω).apply_symm_apply (polarPair Q n x)) y

theorem polarStar_commutes (ρ : Representation ℂ K V)
    (hq : ∀ k x y, Q (ρ k x) (ρ k y) = Q x y)
    (hd : ∀ k, (ρ k).det = 1) (k : K) (x : ⋀[ℂ]^n V) :
    polarStar Q hm ω hω (exteriorPower.map n (ρ k) x) =
      exteriorPower.map n (ρ k) (polarStar Q hm ω hω x) := by
  have ht := topExteriorMap_eq_det (ρ k)
  rw [hm, hd k, one_smul] at ht
  apply (exteriorVolumeDuality hm ω hω).injective
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, exteriorPower.map n (ρ k) z = y :=
    ⟨columnAction ρ n k⁻¹ y, Representation.self_inv_apply (columnAction ρ n) k _⟩
  change ω (wedgeProduct _ _) = ω (wedgeProduct _ _)
  rw [polarStar_apply, polarPair_invariant Q _ (hq k), ← wedgeProduct_natural, ht,
    LinearMap.id_apply, polarStar_apply]

end ClassicalFPP.SectionSix
