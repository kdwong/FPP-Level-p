import AlgebraicFPP.SphericalInduction
import AlgebraicFPP.SphericalRegular

/-! The spherical compact realization as regular functions. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace SphericalInduction
open RationalComodule SectionTen WithConv
variable (D : SphericalInduction R τ ν d)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "σ₀" => Equiv.refl (Fin (n+1))

/-- Restriction to the compact group and the functionals on the traceless
compact type. The same functions occur at every permutation of the exponent. -/
structure CompactPicture where
  embed : ∀ σ, (D.principal σ).V →ₗ[ℂ] ℂ ⊗[ℝ] A
  injective : ∀ σ, Function.Injective (embed σ)
  constant : ∀ σ, embed σ (D.constant σ) = 1
  translate : ∀ σ (k : R.K) x,
    embed σ ((D.principal σ).compactAction k x) =
      atPoint (R.point k) (inferInstance : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] A)) (embed σ x)
  diagonal : Diagonal n → Module.Dual ℂ (Fin τ.dim → ℂ)
  faithful : ∀ v, v ≠ 0 → diagonal v ≠ 0
  evaluate : ∀ σ v w (k : R.K),
    R.point k (embed σ (D.coefficients σ v w)) =
      diagonal v (R.action τ.action k w)

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)

include E in
/-- A constant function is fixed by translations. -/
theorem fixed (σ : S) (k : R.K) :
    (D.principal σ).compactAction k (D.constant σ) = D.constant σ := by
  apply E.injective σ
  rw [E.translate,E.constant]
  apply R.separates
  intro p
  rw [regular_eval_atPoint,map_one,map_one]

include E in
/-- The fixed subspace is spanned by the spherical vector. -/
theorem line (σ : S) (x : (D.principal σ).V)
    (h : ∀ k, (D.principal σ).compactAction k x = x) :
    ∃ a : ℂ, x = a • D.constant σ := by
  let y := E.embed σ x
  refine ⟨(1 : Points (B₀)).ofConv y, E.injective σ ?_⟩
  rw [map_smul,E.constant]
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  have he := regular_eval_atPoint (1 : Points (B₀)).ofConv (R.point k) (E.embed σ x)
  change (1 : Points (B₀)).ofConv _ = (1 * R.pointsEquiv k).ofConv _ at he
  rw [← E.translate,h,one_mul] at he
  rw [map_smul,map_one,smul_eq_mul,mul_one]
  exact he.symm

theorem same_coefficient (σ ρ : S) (v : Diagonal n) (w : Fin τ.dim → ℂ) :
    E.embed σ (D.coefficients σ v w) = E.embed ρ (D.coefficients ρ v w) := by
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  rw [E.evaluate,E.evaluate]

/-- A nonzero diagonal is detected by a coordinate vector at the identity. -/
theorem column (σ : S) (v : Diagonal n) (hv : v ≠ 0) :
    ∃ j : Fin τ.dim, E.embed σ (D.coefficients σ v (Pi.single j 1)) ≠ 0 := by
  by_contra! h
  apply E.faithful v hv
  have he (j : Fin τ.dim) : E.diagonal v (Pi.single j 1) = 0 := by
    have H := E.evaluate σ v (Pi.single j 1) 1
    rw [h,map_zero,map_one] at H
    exact H.symm
  apply LinearMap.ext
  intro w
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ) : Fin τ.dim → ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hw]
  simp only [map_sum,map_smul,he,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

/-- A normalizer representative acts by left translation on the
coefficient functions. -/
theorem translate_coefficient (σ : S) (k : R.K) {u v : Diagonal n}
    (hk : ∀ w, E.diagonal u w = E.diagonal v (R.action τ.action k w))
    (w : Fin τ.dim → ℂ) :
    E.embed σ (D.coefficients σ u w) =
      leftTranslate (R.pointsEquiv k) (E.embed σ (D.coefficients σ v w)) := by
  apply R.separates
  intro p
  obtain ⟨g,rfl⟩ := R.point_surjective p
  rw [E.evaluate,hk]
  change _ = (R.pointsEquiv g).ofConv _
  rw [leftTranslate_eval,← map_mul]
  change _ = R.point (k*g) _
  rw [E.evaluate,map_mul]
  rfl

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
