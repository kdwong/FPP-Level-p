import ClassicalFPP.SplitSymplecticEndTensorAction
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The multiplication and contraction maps used in the quaternionic exchange. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

open SplitSymplecticEnd (linearPolynomial definingDerivation definingPolynomialAction)

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "P" => MvPolynomial I ℂ
local notation "𝔤" => Matrix I I ℂ

instance exchangePolynomialLieRingModule : LieRingModule 𝔤 P :=
  LieRingModule.compLieHom P definingPolynomialAction

instance exchangePolynomialLieModule : LieModule ℂ 𝔤 P :=
  LieModule.compLieHom P definingPolynomialAction

/-- Multiplication `Sym(V) ⊗ V → Sym(V)`. -/
def exchangeSymmetrization : P ⊗[ℂ] V →ₗ[ℂ] P :=
  TensorProduct.lift ((LinearMap.mul ℂ P).compl₂ linearPolynomial)

omit [DecidableEq I] in
@[simp] theorem exchangeSymmetrization_tmul (p : P) (v : V) :
    exchangeSymmetrization (p ⊗ₜ[ℂ] v) = p * linearPolynomial v := rfl

/-- Multiplication is equivariant for the actual defining matrix action. -/
def exchangeSymmetrizationLieHom : P ⊗[ℂ] V →ₗ⁅ℂ, 𝔤⁆ P where
  __ := exchangeSymmetrization
  map_lie' {M} {t} := by
    change exchangeSymmetrization ⁅M, t⁆ = ⁅M, exchangeSymmetrization t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]
    | tmul p v =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, exchangeSymmetrization_tmul,
        exchangeSymmetrization_tmul, exchangeSymmetrization_tmul]
      change definingDerivation M p * linearPolynomial v +
        p * linearPolynomial (M *ᵥ v) = definingDerivation M (p * linearPolynomial v)
      rw [Derivation.leibniz, SplitSymplecticEnd.definingDerivation_linear]
      simp only [smul_eq_mul]
      ring

/-- The constant derivation defined by contraction with `B(v,·)`. -/
def exchangeDirectionalDerivation (B : LinearMap.BilinForm ℂ V) (v : V) : Derivation ℂ P P :=
  mkDerivation ℂ fun i ↦ C (B v (Pi.single i 1))

omit [Fintype I] in
@[simp] theorem exchangeDirectionalDerivation_X (B : LinearMap.BilinForm ℂ V) (v : V) (i : I) :
    exchangeDirectionalDerivation B v (X i) = C (B v (Pi.single i 1)) := mkDerivation_X _ _ _

theorem exchangeDirectionalDerivation_linear (B : LinearMap.BilinForm ℂ V) (v w : V) :
    exchangeDirectionalDerivation B v (linearPolynomial w) = C (B v w) := by
  have he : (exchangeDirectionalDerivation B v).toLinearMap.comp linearPolynomial =
      (Algebra.linearMap ℂ P).comp (B v) := by
    apply (Pi.basisFun ℂ I).ext
    intro i
    simp only [LinearMap.comp_apply, Pi.basisFun_apply,
      SplitSymplecticEnd.linearPolynomial_basis, Derivation.coeFn_coe,
      exchangeDirectionalDerivation_X, Algebra.linearMap_apply]
    rfl
  exact LinearMap.congr_fun he w

def exchangeDirectionalDerivationHom (B : LinearMap.BilinForm ℂ V) : V →ₗ[ℂ] Derivation ℂ P P where
  toFun := exchangeDirectionalDerivation B
  map_add' v w := by
    apply derivation_ext
    intro i
    simp [exchangeDirectionalDerivation, mkDerivation_X]
  map_smul' c v := by
    apply derivation_ext
    intro i
    simp [exchangeDirectionalDerivation, mkDerivation_X, smul_eq_C_mul]

/-- Symplectic contraction `Sym(V) ⊗ V → Sym(V)`. -/
def exchangeContraction (B : LinearMap.BilinForm ℂ V) : P ⊗[ℂ] V →ₗ[ℂ] P :=
  TensorProduct.lift (((LieModule.toEnd ℂ (Derivation ℂ P P) P).toLinearMap.comp
    (exchangeDirectionalDerivationHom B)).flip)

omit [Fintype I] in
@[simp] theorem exchangeContraction_tmul (B : LinearMap.BilinForm ℂ V) (p : P) (v : V) :
    exchangeContraction B (p ⊗ₜ[ℂ] v) = exchangeDirectionalDerivation B v p := rfl

/-- Infinitesimal preservation of the bilinear form implies the required
commutator identity for contraction. -/
theorem exchangeDirectionalDerivation_commutator (B : LinearMap.BilinForm ℂ V) (M : 𝔤)
    (hM : ∀ v w, B (M *ᵥ v) w + B v (M *ᵥ w) = 0) (v : V) :
    ⁅definingDerivation M, exchangeDirectionalDerivation B v⁆ =
      exchangeDirectionalDerivation B (M *ᵥ v) := by
  apply derivation_ext
  intro i
  rw [Derivation.commutator_apply, exchangeDirectionalDerivation_X,
    SplitSymplecticEnd.definingDerivation_X, exchangeDirectionalDerivation_linear,
    exchangeDirectionalDerivation_X]
  have he := hM v (Pi.single i 1)
  have hz : definingDerivation M (C (B v (Pi.single i 1))) = 0 := by simp
  rw [hz, zero_sub, ← map_neg]
  congr 1
  linear_combination -he

/-- Contraction is equivariant for every matrix Lie algebra preserving `B`. -/
def exchangeContractionLieHom (B : LinearMap.BilinForm ℂ V) (H : LieSubalgebra ℂ 𝔤)
    (hH : ∀ M : H, ∀ v w, B (M.val *ᵥ v) w + B v (M.val *ᵥ w) = 0) :
    P ⊗[ℂ] V →ₗ⁅ℂ, H⁆ P where
  __ := exchangeContraction B
  map_lie' {M} {t} := by
    change exchangeContraction B ⁅M, t⁆ = ⁅M, exchangeContraction B t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]
    | tmul p v =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, exchangeContraction_tmul,
        exchangeContraction_tmul, exchangeContraction_tmul]
      change exchangeDirectionalDerivation B v (definingDerivation M.val p) +
        exchangeDirectionalDerivation B (M.val *ᵥ v) p =
          definingDerivation M.val (exchangeDirectionalDerivation B v p)
      have he := congrArg (fun D : Derivation ℂ P P ↦ D p)
        (exchangeDirectionalDerivation_commutator B M.val (hH M) v)
      simp only [Derivation.commutator_apply] at he
      linear_combination -he

end ClassicalFPP.SectionFive
