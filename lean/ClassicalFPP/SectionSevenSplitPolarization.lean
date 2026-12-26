import ClassicalFPP.SectionSixPolarizedRealStructure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Real isotropic coordinates for the general linear subgroup
of the split orthogonal group. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven


def splitSigns (n : ℕ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

abbrev splitForm (n : ℕ) := QuadraticMap.weightedSumSquares ℝ (splitSigns n)

variable {n : ℕ}

/-- The quadratic form on these coordinates is vᵗw. -/
def isotropicCoordinates {𝕜 : Type*} [Field 𝕜] (v w : Fin n → 𝕜) :
    Fin n ⊕ Fin n → 𝕜 :=
  Sum.elim (fun i ↦ (v i + w i) / 2) (fun i ↦ (v i - w i) / 2)

theorem isotropic_full (x : Fin n ⊕ Fin n → ℝ) :
    ∃ v w, isotropicCoordinates v w = x := by
  refine ⟨fun i ↦ x (.inl i) + x (.inr i), fun i ↦ x (.inl i) - x (.inr i), ?_⟩
  funext i
  cases i <;> simp only [isotropicCoordinates, Sum.elim_inl, Sum.elim_inr] <;> ring

variable (n)

def splitIsometry :
    QuadraticMap.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℂ (fun p ↦ (splitSigns n p : ℂ)))
      (spinPolarizationForm n) where
  toLinearEquiv := {
    toFun := fun x ↦ (fun i ↦ x (.inl i) + x (.inr i), fun i ↦ x (.inl i) - x (.inr i))
    invFun := fun t ↦ isotropicCoordinates t.1 t.2
    map_add' := by intros; ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
    map_smul' := by
      intros
      apply Prod.ext <;> funext i <;> simp [mul_add, mul_sub]
    left_inv := by
      intro x
      funext i
      cases i <;> simp only [isotropicCoordinates, Sum.elim_inl, Sum.elim_inr] <;> ring
    right_inv := by
      intro x
      apply Prod.ext <;> funext i <;>
        simp only [isotropicCoordinates, Sum.elim_inl, Sum.elim_inr] <;> ring }
  map_app' x := by
    change spinPolarizationForm n (fun i ↦ x (.inl i) + x (.inr i),
      fun i ↦ x (.inl i) - x (.inr i)) = _
    simp only [spinPolarizationForm, sum_apply, QuadraticMap.linMulLin_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib, splitSigns, Sum.elim_inl, Sum.elim_inr,
      Complex.ofReal_neg, Complex.ofReal_one]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)

local notation "C" => CliffordAlgebra (spinPolarizationForm n)
local notation "F" => CliffordAlgebra.equivOfIsometry (splitIsometry n)

def splitEmbedding : CliffordAlgebra (splitForm n) →ₐ[ℝ] C :=
  ((F).restrictScalars ℝ).toAlgHom.comp (complexifyCoordinateClifford (splitSigns n))

theorem splitEmbedding_injective : Function.Injective (splitEmbedding n) :=
  (F).injective.comp (complexifyCoordinateClifford_injective (splitSigns n))

theorem splitEmbedding_ι (v w : Fin n → ℝ) :
    splitEmbedding n (CliffordAlgebra.ι (splitForm n) (isotropicCoordinates v w)) =
      CliffordAlgebra.ι (spinPolarizationForm n) (fun i ↦ (v i : ℂ), fun i ↦ (w i : ℂ)) := by
  change (F) (complexifyCoordinateClifford (splitSigns n) _) = _
  rw [complexifyCoordinateClifford_ι]
  have h (x) : (F) (CliffordAlgebra.ι _ x) =
      CliffordAlgebra.ι (spinPolarizationForm n) (splitIsometry n x) :=
    CliffordAlgebra.map_apply_ι (splitIsometry n).toIsometry x
  rw [h]
  congr 1
  apply Prod.ext <;> funext i
  · change ((v i + w i) / 2 : ℝ) + (((v i - w i) / 2 : ℝ) : ℂ) = (v i : ℂ)
    push_cast
    ring
  · change ((v i + w i) / 2 : ℝ) - (((v i - w i) / 2 : ℝ) : ℂ) = (w i : ℂ)
    push_cast
    ring

def splitConjugation : C ≃ₐ[ℝ] C :=
  ((F).symm.restrictScalars ℝ).trans
    ((coordinateCliffordRealStructure (splitSigns n)).trans ((F).restrictScalars ℝ))

theorem real_of_fixed {x : C} (hx : splitConjugation n x = x) :
    ∃ a, splitEmbedding n a = x := by
  have h : coordinateCliffordRealStructure (splitSigns n) ((F).symm x) = (F).symm x :=
    ((F).symm_apply_apply _).symm.trans (congrArg (F).symm hx)
  obtain ⟨a, ha⟩ := (coordinateCliffordRealStructure_fixed_iff (splitSigns n) _).mp h
  exact ⟨a, (congrArg (F) ha).trans ((F).apply_symm_apply _)⟩

theorem splitConjugation_ι (v w : Fin n → ℂ) :
    splitConjugation n (CliffordAlgebra.ι (spinPolarizationForm n) (v,w)) =
      CliffordAlgebra.ι (spinPolarizationForm n)
        (fun i ↦ starRingEnd ℂ (v i), fun i ↦ starRingEnd ℂ (w i)) := by
  have h (x) : (F).symm (CliffordAlgebra.ι (spinPolarizationForm n) x) =
      CliffordAlgebra.ι _ (isotropicCoordinates x.1 x.2) :=
    CliffordAlgebra.map_apply_ι (splitIsometry n).symm.toIsometry x
  apply (F).symm.injective
  change (F).symm ((F) (coordinateCliffordRealStructure (splitSigns n)
      ((F).symm _))) = _
  rw [AlgEquiv.symm_apply_apply, h, h, coordinateCliffordRealStructure_ι]
  congr 1
  funext i
  cases i <;> simp [isotropicCoordinates, map_ofNat]

end ClassicalFPP.SectionSeven
