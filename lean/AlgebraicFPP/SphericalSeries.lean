import AlgebraicFPP.SphericalReciprocity
import AlgebraicFPP.SphericalDiagonal
import AlgebraicFPP.SphericalShift

/-! The ordinary spherical series in the compact realization. -/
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

/-- The inducing parabolic acts at the identity by the shifted diagonal
character. The compact and parabolic projections of the noncompact
directions determine the full differential on the constant function. -/
def SphericalInduction.ofFunctions
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (ha : ∀ w, ∑ j, a w j = 0)
    (hm : ∀ m ∈ M, ∀ w, a (R.action τ.action m w) = a w)
    (q : LieSubalgebra ℂ l) (δ : q → I → ℂ)
    (he : ∀ σ (Z : q) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (δ Z) * (F σ).value x)
    (D : (Fin τ.dim → ℂ) → l)
    (hD : ∀ k w, R.pair.adjoint k (D w) = D (R.action τ.action k w))
    (b : (Fin τ.dim → ℂ) → q) (hb : ∀ w, δ (b w) = a w)
    (hk : ∀ w, ∃ Y : R.pair.group.Lie, D w = (b w).val + R.pair.embedding Y) :
    SphericalInduction R τ ν d :=
  SphericalInduction.ofParabolic V (fun σ ↦ (F σ).spherical) (fun σ ↦ (F σ).fixed)
    (fun σ ↦ (F σ).value) (fun σ ↦ (F σ).spherical_value) (fun σ ↦ (F σ).separates)
    (fun σ v ↦ (F σ).coefficient τ.action (traceFunctional a v)
      (fun m h w ↦ traceFunctional_fixed a v _ _ (hm m h w))) a ha
    (fun σ v w ↦ (F σ).value_coefficient τ.action _ _ w)
    q (fun σ Z ↦ normalizedExponent d ν σ (δ Z))
    (fun σ Z ↦ he σ Z _) D hD b hk
    (fun σ w ↦ by rw [hb]; rfl)

/-- Compact reciprocity supplies all the matrix coefficients used in
the sign argument. Faithfulness only uses the inclusion of real diagonal
matrices in the traceless representation. -/
def SphericalInduction.functionPicture
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (ha : ∀ w, ∑ j, a w j = 0)
    (hm : ∀ m ∈ M, ∀ w, a (R.action τ.action m w) = a w)
    (q : LieSubalgebra ℂ l) (δ : q → I → ℂ)
    (he : ∀ σ (Z : q) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (δ Z) * (F σ).value x)
    (D : (Fin τ.dim → ℂ) → l)
    (hD : ∀ k w, R.pair.adjoint k (D w) = D (R.action τ.action k w))
    (b : (Fin τ.dim → ℂ) → q) (hb : ∀ w, δ (b w) = a w)
    (hk : ∀ w, ∃ Y : R.pair.group.Lie, D w = (b w).val + R.pair.embedding Y)
    (hdiag : ∀ v : Diagonal n, ∃ w, ∀ j, a w j = (v.val j : ℂ)) :
    (SphericalInduction.ofFunctions V F a ha hm q δ he D hD b hb hk).CompactPicture where
  embed σ := (F σ).embed
  injective σ := (F σ).injective
  constant σ := (F σ).spherical_embed
  translate σ := (F σ).translate
  diagonal := traceFunctional a
  faithful := traceFunctional_ne_zero a hdiag
  evaluate σ v w k := (F σ).value_vector τ.action (traceFunctional a v)
    (fun m h w ↦ traceFunctional_fixed a v _ _ (hm m h w)) w k

end SectionNine
end ClassicalFPP
