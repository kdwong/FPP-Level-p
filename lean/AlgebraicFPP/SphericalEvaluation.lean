import AlgebraicFPP.SphericalHaar
import ClassicalFPP.SectionThreeAlgebraicMixedPairing

/-! Evaluation at the identity and the pairing of compact matrix coefficients. -/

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
local notation "Y" => (D.principal Fin.revPerm)
local notation "X" => (D.principal σ₀)

open scoped ComplexConjugate

/-- Evaluation at the identity in the compact realization. -/
def evaluation (σ : S) : (D.principal σ).V →ₗ[ℂ] ℂ :=
  (1 : Points (B₀)).ofConv.toLinearMap.comp (E.embed σ)

theorem evaluation_translate (σ : S) (x : (D.principal σ).V) (p : Points (B₀)) :
    E.evaluation σ
      (atPoint p.ofConv (Representations.coaction (P := P) (R := R) (D.principal σ)) x) =
        p.ofConv (E.embed σ x) := by
  obtain ⟨k,rfl⟩ := R.pointsEquiv.surjective p
  change E.evaluation σ (atPoint (R.point k)
    (Representations.coaction (P := P) (R := R) (D.principal σ)) x) = _
  rw [← R.action_apply,Representations.action_coaction]
  change (1 : Points (B₀)).ofConv (E.embed σ _) = _
  rw [E.translate, regular_eval_atPoint]
  change (1 * R.pointsEquiv k).ofConv _ = _
  rw [one_mul]

/-- The Hermitian form on the inducing line. -/
def lineForm : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ where
  toFun z := LinearMap.mul ℂ ℂ (conj z)
  map_add' x y := by rw [map_add,map_add]
  map_smul' z x := by
    apply LinearMap.ext
    intro y
    change conj (z * x) * y = conj z * (conj x * y)
    rw [map_mul,mul_assoc]

/-- The product of two regular functions is the mixed matrix coefficient
of their evaluations on the inducing line. -/
theorem mixed_product (γ : CoordinateConjugation (ℂ ⊗[ℝ] A)) (v : (Y).V) (w : (X).V) :
    γ.equiv (E.embed Fin.revPerm v) * E.embed σ₀ w =
    mixedEvaluationCoefficient γ R.separates (Representations.coaction (P := P) (R := R) Y) (Representations.coaction (P := P) (R := R) X)
      (E.evaluation Fin.revPerm) (E.evaluation σ₀) lineForm v w := by
  apply R.separates
  intro p
  let t : Points (B₀) := toConv p
  change t.ofConv _ = t.ofConv _
  rw [mixedEvaluationCoefficient_atPoint,E.evaluation_translate,E.evaluation_translate,map_mul]
  change _ = conj ((γ.point t).ofConv _) * _
  rw [γ.point_apply,Complex.conj_conj]

theorem pairing_eq (γ : CoordinateConjugation (ℂ ⊗[ℝ] A)) (y : Module.Dual ℂ (ℂ ⊗[ℝ] A)) :
    E.integralPairing γ y =
      GKCoordinates.algebraicMixedEvaluationForm (P := P) Y X γ R.separates
        (E.evaluation Fin.revPerm) (E.evaluation σ₀) lineForm y := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  exact congrArg y (E.mixed_product γ v w)

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
