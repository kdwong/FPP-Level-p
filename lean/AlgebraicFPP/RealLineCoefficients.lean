import AlgebraicFPP.CompactRealization
import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.RationalCompactForms

/-! A finite-dimensional inducing module and a real affine parameter. -/

noncomputable section

open Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule LieAlgebra
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates B l} [M.Presentation] (Z : Representations.{0} M)

/-- If the inducing space is finite dimensional, its compact
multiplicity spaces are finite dimensional. -/
theorem Representations.compactAdmissible_of_finite_space
    [FiniteDimensional ℂ Z.V] : Z.CompactAdmissible := by
  intro T _ _ _ c
  let _ := c
  let _ := Z.coaction
  let J : TauCeti.Comodule.Hom ℂ B T Z.V →ₗ[ℂ] (T →ₗ[ℂ] Z.V) :=
    { toFun := TauCeti.Comodule.Hom.toLinearMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact Module.Finite.of_injective J TauCeti.Comodule.Hom.toLinearMap_injective

namespace OrdinaryInduction.NormalizedData

variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (N : NormalizedData P.pairCoordinates M)

local notation "p" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection

/-- Purely imaginary infinitesimal scalar action on real parabolic
directions gives a positive form with the required skew-adjointness. -/
theorem exists_parabolic_form_of_imaginary_scalars
    [FiniteDimensional ℂ Z.V] (K : ABPTV.CompactRealization A)
    (h : ∀ (U : p) (Y : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v, Z.action ((π₀) U) v = z • v) :
    ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ (U : p) (Y : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ v w,
        b (Z.action ((π₀) U) v) w + b v (Z.action ((π₀) U) w) = 0 := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε : K.K →* WithConv (B →ₐ[ℂ] ℂ) := 1
  obtain ⟨b, hs, _, hp⟩ := exists_positive_invariant_form_of_compactPoints ε
    (fun _ ↦ continuous_const) Z.coaction
  refine ⟨b, hs, hp, ?_⟩
  intro U Y hu v w
  obtain ⟨z, hz, ha⟩ := h U Y hu
  rw [ha v, ha w, map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  change conj z * b v w + z * b v w = 0
  rw [← add_mul, hz, zero_mul]

/-- A real linear variation of a real split parameter is real at
each real point, including singular ones. -/
theorem real_split_line {a : Type} [AddCommGroup a] [Module ℂ a]
    (S : SplitData N a) (ν ξ : Module.Dual ℂ a)
    (hν : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν (S.projection U)).im = 0)
    (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g₀))
    (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (t : ℝ) (U : p) (W : g₀) (hU : U.val = (1 : ℂ) ⊗ₜ[ℝ] W) :
    ((ν + (t : ℂ) • ξ) (S.projection U)).im = 0 := by
  have hξ : (ξ (S.projection U)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [← hζ, ← hr, hU, complexificationConjugation_tmul, map_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_im,
    Complex.mul_im, hν U W hU, hξ, Complex.ofReal_im, zero_mul, mul_zero, add_zero]

end OrdinaryInduction.NormalizedData
end ClassicalFPP
