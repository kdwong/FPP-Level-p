import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison
import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.SectionFiveQuaternionicGradingReal

/-! Coordinate bases for the actual original quaternionic compact and full Cartans. -/

noncomputable section

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "T" => originalQuaternionicCompactCartan p q
local notation "H" => quaternionicFullCartan ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "W" => Module.Dual ℂ T
local notation "Idx" => Fin p ⊕ Fin q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ G := isKilling_complexification

/-- The coordinate basis of the original quaternionic compact Cartan. -/
def originalQuaternionicCompactCartanBasis : Module.Basis (Fin p ⊕ Fin q) ℂ T :=
  (((Pi.basisFun ℂ (Fin p)).prod (Pi.basisFun ℂ (Fin q))).map
    (originalQuaternionicCompactCartanCoordinates p q).symm)

theorem originalQuaternionicCompactCartanBasis_coordinates (i : Fin p ⊕ Fin q) :
    originalQuaternionicCompactCartanCoordinates p q
      (originalQuaternionicCompactCartanBasis p q i) =
        Sum.elim (fun j : Fin p ↦ (Pi.single j 1, 0))
          (fun j : Fin q ↦ (0, Pi.single j 1)) i := by
  cases i <;> simp [originalQuaternionicCompactCartanBasis,
    Module.Basis.prod_apply, Pi.basisFun_apply]

theorem originalQuaternionicCompactCartanBasis_repr (T₀ : T) (i : Fin p ⊕ Fin q) :
    (originalQuaternionicCompactCartanBasis p q).repr T₀ i =
      Sum.elim (originalQuaternionicCompactCartanCoordinates p q T₀).1
        (originalQuaternionicCompactCartanCoordinates p q T₀).2 i := by
  cases i <;> simp [originalQuaternionicCompactCartanBasis,
    Module.Basis.map_repr, Module.Basis.prod_repr_inl,
    Module.Basis.prod_repr_inr, Pi.basisFun_repr]

/-- Coordinates of a compact weight on the two symplectic factors. -/
def originalQuaternionicCompactWeightCoordinates : W →ₗ[ℂ] (Idx → ℂ) where
  toFun μ i := μ (originalQuaternionicCompactCartanBasis p q i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalQuaternionicCompactWeightCoordinates_injective :
    Function.Injective (originalQuaternionicCompactWeightCoordinates p q) := by
  intro μ ν he
  apply (originalQuaternionicCompactCartanBasis p q).ext
  intro i
  exact congrFun he i

/-- The coordinate Hermitian form, regarded as a real bilinear form. -/
def originalQuaternionicCompactCoordinateForm : LinearMap.BilinForm ℝ W :=
  hermitianRealPart (((matrixSesquilinear (1 : Matrix Idx Idx ℂ)).compl₂
    (originalQuaternionicCompactWeightCoordinates p q)).comp
      (originalQuaternionicCompactWeightCoordinates p q))

theorem originalQuaternionicCompactCoordinateForm_apply (μ ν : W) :
    originalQuaternionicCompactCoordinateForm p q μ ν =
      (star (originalQuaternionicCompactWeightCoordinates p q μ) ⬝ᵥ
        originalQuaternionicCompactWeightCoordinates p q ν).re := by
  change (matrixSesquilinear (1 : Matrix Idx Idx ℂ)
    (originalQuaternionicCompactWeightCoordinates p q μ)
    (originalQuaternionicCompactWeightCoordinates p q ν)).re = _
  rw [matrixSesquilinear_apply, Matrix.one_mulVec]

theorem originalQuaternionicCompactCoordinateForm_symmetric :
    (originalQuaternionicCompactCoordinateForm p q).IsSymm := by
  refine ⟨?_⟩
  intro μ ν
  rw [originalQuaternionicCompactCoordinateForm_apply,
    originalQuaternionicCompactCoordinateForm_apply]
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem originalQuaternionicCompactCoordinateForm_positive (μ : W) (hμ : μ ≠ 0) :
    0 < originalQuaternionicCompactCoordinateForm p q μ μ := by
  have hcoord : originalQuaternionicCompactWeightCoordinates p q μ ≠ 0 := by
    intro he
    exact hμ (originalQuaternionicCompactWeightCoordinates_injective p q
      (he.trans (map_zero (originalQuaternionicCompactWeightCoordinates p q)).symm))
  obtain ⟨i, hi⟩ : ∃ i, originalQuaternionicCompactWeightCoordinates p q μ i ≠ 0 := by
    by_contra! he
    exact hcoord (funext he)
  rw [originalQuaternionicCompactCoordinateForm_apply]
  have ht (z : ℂ) : (conj z * z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, ht]
  exact Finset.sum_pos' (fun k _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- The full-Cartan weight basis dual to the compact coordinate basis. -/
def originalQuaternionicFullWeightBasis :
    Module.Basis (Fin p ⊕ Fin q) ℂ (Module.Dual ℂ H) :=
  ((originalQuaternionicCompactCartanBasis p q).map
    (originalQuaternionicCartanEquiv p q).toLinearEquiv).dualBasis

theorem originalQuaternionicFullWeightBasis_eval (i : Fin p ⊕ Fin q) (H₀ : H) :
    originalQuaternionicFullWeightBasis p q i H₀ =
      minusculeCartanEquiv (quaternionicFullCartanEquiv ε hε H₀) i := by
  rw [originalQuaternionicFullWeightBasis, Module.Basis.dualBasis_apply,
    Module.Basis.map_repr]
  change (originalQuaternionicCompactCartanBasis p q).repr
    ((originalQuaternionicCartanEquiv p q).symm H₀) i = _
  rw [originalQuaternionicCompactCartanBasis_repr]
  have h := originalQuaternionicCartanEquiv_coordinates p q
    ((originalQuaternionicCartanEquiv p q).symm H₀)
  simp only [LieEquiv.apply_symm_apply] at h
  exact congrFun h.symm i

theorem originalQuaternionicCompactCartanBasis_imaginary_compact (i : Idx) :
    ∃ Y : (P).kReal,
      (((originalQuaternionicCompactCartanBasis p q i : T).val : (P).k) : G) =
        Complex.I ⊗ₜ[ℝ] (Y : quaternionicSymplecticRealLie ε) := by
  let a : Idx → ℝ := Pi.single i 1
  have hb : originalQuaternionicCartanEquiv p q
      (originalQuaternionicCompactCartanBasis p q i) =
      quaternionicFullCartanParameter ε hε a := by
    apply (quaternionicFullCartanEquiv ε hε).injective
    apply (minusculeCartanEquiv (I := Idx)).injective
    change minusculeCartanEquiv (quaternionicFullCartanEquiv ε hε
      (originalQuaternionicCartanEquiv p q
        (originalQuaternionicCompactCartanBasis p q i))) =
      minusculeCartanEquiv (quaternionicFullCartanEquiv ε hε
        (quaternionicFullCartanParameter ε hε a))
    rw [originalQuaternionicCartanEquiv_coordinates,
      originalQuaternionicCompactCartanBasis_coordinates,
      quaternionicFullCartanEquiv_parameter,
      symplecticDiagonalParameter_coordinates]
    ext j
    cases i <;> cases j <;> simp [a, Pi.single_apply] <;>
      split_ifs <;> norm_num
  obtain ⟨Y, hY⟩ := quaternionicDiagonalGrading_imaginary_compact ε hε a
  refine ⟨Y, ?_⟩
  calc
    _ = (originalQuaternionicCartanEquiv p q
      (originalQuaternionicCompactCartanBasis p q i)).val :=
        (originalQuaternionicCartanEquiv_include p q _).symm
    _ = (quaternionicFullCartanParameter ε hε a).val := congrArg Subtype.val hb
    _ = quaternionicDiagonalGrading ε hε a := rfl
    _ = _ := hY

theorem originalQuaternionicCompactWeightCoordinates_real (μ : W)
    (hμ : ∀ T₀ : T, ∀ Y : (P).kReal,
      (((T₀ : T).val : (P).k) : G) =
        Complex.I ⊗ₜ[ℝ] (Y : quaternionicSymplecticRealLie ε) →
        (μ T₀).im = 0) (i : Idx) :
    (originalQuaternionicCompactWeightCoordinates p q μ i).im = 0 := by
  obtain ⟨Y, hY⟩ := originalQuaternionicCompactCartanBasis_imaginary_compact p q i
  exact hμ (originalQuaternionicCompactCartanBasis p q i) Y hY

local notation "R" => IsKilling.rootSystem H

/-- The normalized full invariant form has the compact coordinate formula,
provided the full roots have the standard symplectic coordinate description. -/
theorem originalQuaternionicNormalizedForm_compact
    (hRoots : Set.range (R).root =
      SectionFour.symplecticCoordinateRoots (originalQuaternionicFullWeightBasis p q))
    (i₀ : Fin p ⊕ Fin q) (μ ν : Module.Dual ℂ T) :
    (SectionFour.normalizedSymplecticInvariantForm (R) (R).toInvariantForm
      (originalQuaternionicFullWeightBasis p q) hRoots i₀).form
      (μ.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)
      (ν.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap) =
        ∑ i, μ (originalQuaternionicCompactCartanBasis p q i) *
          ν (originalQuaternionicCompactCartanBasis p q i) := by
  exact SectionFour.normalizedSymplecticInvariantForm_compact
    (R) (R).toInvariantForm (originalQuaternionicCompactCartanBasis p q)
    (originalQuaternionicCartanEquiv p q) hRoots i₀ μ ν

/-- Agreement of the coordinate Hermitian form with the normalized full
invariant form on compact weights having real coordinate values. -/
theorem originalQuaternionicCompactCoordinateForm_agrees
    (hRoots : Set.range (R).root =
      SectionFour.symplecticCoordinateRoots (originalQuaternionicFullWeightBasis p q))
    (i₀ : Fin p ⊕ Fin q) (μ ν : W)
    (hμ : ∀ i, (originalQuaternionicCompactWeightCoordinates p q μ i).im = 0) :
    originalQuaternionicCompactCoordinateForm p q μ ν =
      ((SectionFour.normalizedSymplecticInvariantForm (R) (R).toInvariantForm
        (originalQuaternionicFullWeightBasis p q) hRoots i₀).form
        (μ.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)
        (ν.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)).re := by
  apply (originalQuaternionicCompactCoordinateForm_apply p q μ ν).trans
  apply Eq.trans _
    (congrArg Complex.re (originalQuaternionicNormalizedForm_compact p q hRoots i₀ μ ν)).symm
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  have hi : conj (originalQuaternionicCompactWeightCoordinates p q μ i) =
      originalQuaternionicCompactWeightCoordinates p q μ i := by
    apply Complex.ext <;> simp [hμ i]
  rw [hi]
  rfl

theorem originalQuaternionicCompactCoordinateForm_agrees_real
    (hRoots : Set.range (R).root =
      SectionFour.symplecticCoordinateRoots (originalQuaternionicFullWeightBasis p q))
    (i₀ : Idx) (μ ν : W)
    (hμ : ∀ T₀ : T, ∀ Y : (P).kReal,
      (((T₀ : T).val : (P).k) : G) =
        Complex.I ⊗ₜ[ℝ] (Y : quaternionicSymplecticRealLie ε) →
        (μ T₀).im = 0) :
    originalQuaternionicCompactCoordinateForm p q μ ν =
      ((SectionFour.normalizedSymplecticInvariantForm (R) (R).toInvariantForm
        (originalQuaternionicFullWeightBasis p q) hRoots i₀).form
        (μ.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)
        (ν.comp (originalQuaternionicCartanEquiv p q).symm.toLinearMap)).re :=
  originalQuaternionicCompactCoordinateForm_agrees p q hRoots i₀ μ ν
    (originalQuaternionicCompactWeightCoordinates_real p q μ hμ)

end ClassicalFPP.SectionFive
