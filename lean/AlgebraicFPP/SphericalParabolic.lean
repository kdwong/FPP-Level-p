import AlgebraicFPP.SphericalInduction
import AlgebraicFPP.SphericalDifferentiation

/-! Passage from ordinary normalized induction to the spherical formula. -/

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

/-- A scalar displacement of the inducing exponent does not contribute
on a diagonal of trace zero. -/
theorem sphericalWeight_trace (d : ℝ) (ν : I → ℝ) (σ : S) (a : I → ℂ)
    (h : ∑ j, a j = 0) :
    ∑ j, ((sphericalWeight d ν σ).val j : ℂ) * a j =
      ∑ j, ((ν (σ j) + d * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * a j := by
  let c := (∑ j : I, (ν (σ j) - d * j.val)) / (n+1 : ℝ) + d * (n : ℝ)/2
  have he (j : I) :
      (sphericalWeight d ν σ).val j =
        ν (σ j) + d * ((n : ℝ)/2 - j.val) - c := by
    simp only [sphericalWeight,project,LinearMap.coe_mk,AddHom.coe_mk,c]
    ring
  simp only [he,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h,mul_zero,sub_zero]


/-- Construction from ordinary parabolic induction. The evaluation
functionals are the restrictions to the identity. The projection of a
traceless direction onto the diagonal of the parabolic is denoted by $a$.
The second summand of the normalized exponent is the half-sum of roots. -/
def SphericalInduction.ofParabolic
    (V : S → GK.{0} R.pair)
    (u : ∀ σ, (V σ).V)
    (hu : ∀ σ k, (V σ).compactAction k (u σ) = u σ)
    (ev : ∀ σ, (V σ).V →ₗ[ℂ] ℂ) (h₁ : ∀ σ, ev σ (u σ) = 1)
    (hsep : ∀ σ x y, (∀ k, ev σ ((V σ).compactAction k x) =
      ev σ ((V σ).compactAction k y)) → x = y)
    (c : ∀ σ, Diagonal n → (R.action τ.action).IntertwiningMap (V σ).compactAction)
    (a : (Fin τ.dim → ℂ) → I → ℂ) (ha : ∀ w, ∑ j, a w j = 0)
    (hc : ∀ σ v w, ev σ (c σ v w) = ∑ j, (v.val j : ℂ) * a w j)
    (q : LieSubalgebra ℂ l)
    (χ : S → q → ℂ)
    (he : ∀ σ (Z : q), ev σ ((V σ).lieAction Z.val (u σ)) = χ σ Z * ev σ (u σ))
    (D : (Fin τ.dim → ℂ) → l)
    (hD : ∀ k w, R.pair.adjoint k (D w) = D (R.action τ.action k w))
    (b : (Fin τ.dim → ℂ) → q)
    (hk : ∀ w, ∃ Y : R.pair.group.Lie, D w = (b w).val + R.pair.embedding Y)
    (hχ : ∀ σ w, χ σ (b w) =
      ∑ j, ((ν (σ j) + d * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * a w j) :
    SphericalInduction R τ ν d where
  principal := V
  constant := u
  coefficients := c
  add σ v v' w := by
    apply hsep σ
    intro k
    simp only [map_add,← Representation.IntertwiningMap.isIntertwining,hc,
      Submodule.coe_add,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  real σ r v w := by
    apply hsep σ
    intro k
    simp only [map_smul,← Representation.IntertwiningMap.isIntertwining,hc,
      Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Finset.mul_sum,mul_assoc]
  direction := D
  derivative σ w := by
    refine derivative_of_parabolic (V σ) (R.action τ.action) (u σ) (hu σ)
      (ev σ) (h₁ σ) (hsep σ) q (χ σ) (he σ) D hD b hk (c σ _) ?_ w
    intro z
    rw [hc,hχ,sphericalWeight_trace d ν σ _ (ha z)]

end SectionNine
end ClassicalFPP
