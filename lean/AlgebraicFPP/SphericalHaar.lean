import AlgebraicFPP.SphericalTrace
import AlgebraicFPP.SphericalCompactPicture

/-! The pairing in the compact realization of spherical induction. -/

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

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)
  (γ : CoordinateConjugation (ℂ ⊗[ℝ] A)) (y : Module.Dual ℂ (ℂ ⊗[ℝ] A))

/-- Integration of products of opposite compact coefficients. -/
def integralPairing : D.Opposite :=
  ((regularForm γ y).comp (E.embed Fin.revPerm)).compl₂ (E.embed σ₀)

theorem integralPairing_apply (v w) :
    E.integralPairing γ y v w = regularForm γ y (E.embed Fin.revPerm v) (E.embed σ₀ w) :=
  rfl

theorem integralPairing_constant (hy : y 1 = 1) :
    E.integralPairing γ y (D.constant Fin.revPerm) (D.constant σ₀) = 1 := by
  rw [integralPairing_apply,E.constant,E.constant]
  change y (γ.equiv 1 * 1) = 1
  rw [γ.map_one,one_mul,hy]

theorem integralPairing_row
    (h : ∀ k : R.K, ∀ a,
      y (atPoint (R.point k) (inferInstance : TauCeti.Comodule ℂ (B₀) (B₀)) a) = y a)
    (k : R.K) (v : (D.principal σ₀).V) :
    E.integralPairing γ y (D.constant Fin.revPerm) ((D.principal σ₀).compactAction k v) =
      E.integralPairing γ y (D.constant Fin.revPerm) v := by
  rw [integralPairing_apply,integralPairing_apply,E.constant,E.translate]
  have hu (a : B₀) : regularForm γ y 1 a = y a := by
    change y (γ.equiv 1 * a) = _
    rw [γ.map_one,one_mul]
  rw [hu,hu,h]

/-- Positivity on each nonzero diagonal follows by evaluation at the
identity and positivity of Haar integration on Hermitian squares. -/
theorem integralPairing_positive (h : ∀ x, x ≠ 0 → 0 < (y (γ.equiv x * x)).re)
    (v : Diagonal n) (hv : v ≠ 0) :
    0 < D.compactTrace (E.integralPairing γ y) v v := by
  refine D.compactTrace_pos _ ?_ ?_ v hv
  · intro u w
    rw [integralPairing_apply,E.same_coefficient Fin.revPerm σ₀]
    generalize E.embed σ₀ (D.coefficients σ₀ u w) = a
    by_cases ha : a = 0
    · rw [ha,map_zero,Complex.zero_re]
    exact (h a ha).le
  · intro u hu
    obtain ⟨j,hj⟩ := E.column σ₀ u hu
    refine ⟨j,?_⟩
    rw [integralPairing_apply,E.same_coefficient Fin.revPerm σ₀]
    exact h _ hj

/-- Permutation of diagonal entries preserves the pairing when a real
normalizer representative permutes the corresponding functionals. -/
theorem integralPairing_swap
    (hy : ∀ p : Points (B₀), ∀ a, y (leftTranslate p a) = y a)
    (a c : I) (k : R.K) (hk : γ.point (R.pointsEquiv k) = R.pointsEquiv k)
    (hs : ∀ i w, E.diagonal (diagonalUnit (Equiv.swap a c i)) w =
      E.diagonal (diagonalUnit i) (R.action τ.action k w))
    (i j : I) (w : Fin τ.dim → ℂ) :
    E.integralPairing γ y (D.coefficients Fin.revPerm (diagonalUnit (Equiv.swap a c i)) w)
      (D.coefficients σ₀ (diagonalUnit (Equiv.swap a c j)) w) =
    E.integralPairing γ y (D.coefficients Fin.revPerm (diagonalUnit i) w)
      (D.coefficients σ₀ (diagonalUnit j) w) := by
  rw [integralPairing_apply,integralPairing_apply,
    E.translate_coefficient Fin.revPerm k (hs i),E.translate_coefficient σ₀ k (hs j)]
  exact regular_left_invariant R.separates γ y _ hk hy _ _

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
