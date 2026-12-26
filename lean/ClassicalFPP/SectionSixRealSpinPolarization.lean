import ClassicalFPP.SectionSixSpinVacuum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSpinCliffordAction
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinOrthogonalSummands

/-! The vacuum character on an explicit subgroup of the ORIGINAL real
Clifford Spin group. The unitary-pullback identification and determinant-square
identity remain subsequent assertions. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

abbrev realUnitarySpinForm (n : ℕ) (d : Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (Sum.elim d d)

def complexSpinPolarization (n : ℕ) (d : Fin n → ℝ) :
    ((Fin n ⊕ Fin n) → ℂ) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) where
  toFun x := (fun i ↦ x (.inl i) + Complex.I * x (.inr i),
    fun i ↦ (d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i)))
  map_add' x y := by
    apply Prod.ext <;> funext i
    · change (x (.inl i) + y (.inl i)) + Complex.I * (x (.inr i) + y (.inr i)) =
        (x (.inl i) + Complex.I * x (.inr i)) + (y (.inl i) + Complex.I * y (.inr i))
      ring
    · change (d i : ℂ) * ((x (.inl i) + y (.inl i)) - Complex.I * (x (.inr i) + y (.inr i))) =
        (d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i)) +
          (d i : ℂ) * (y (.inl i) - Complex.I * y (.inr i))
      ring
  map_smul' z x := by
    apply Prod.ext <;> funext i
    · change z * x (.inl i) + Complex.I * (z * x (.inr i)) =
        z * (x (.inl i) + Complex.I * x (.inr i))
      ring
    · change (d i : ℂ) * (z * x (.inl i) - Complex.I * (z * x (.inr i))) =
        z * ((d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i)))
      ring

private theorem spinPolarizationForm_apply (n : ℕ) (z w : Fin n → ℂ) :
    spinPolarizationForm n (z, w) = ∑ i, z i * w i := by
  simp [spinPolarizationForm]

theorem complexSpinPolarization_quadratic (n : ℕ) (d : Fin n → ℝ)
    (x : (Fin n ⊕ Fin n) → ℂ) :
    spinPolarizationForm n (complexSpinPolarization n d x) =
      QuadraticMap.weightedSumSquares ℂ (fun p : Fin n ⊕ Fin n ↦ ((Sum.elim d d p : ℝ) : ℂ)) x := by
  rw [spinPolarizationForm_apply, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x (.inl i) + Complex.I * x (.inr i)) *
    ((d i : ℂ) * (x (.inl i) - Complex.I * x (.inr i))) =
      (d i : ℂ) * (x (.inl i) * x (.inl i)) + (d i : ℂ) * (x (.inr i) * x (.inr i))
  calc
    _ = (d i : ℂ) * (x (.inl i) ^ 2 - Complex.I ^ 2 * x (.inr i) ^ 2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

def complexSpinPolarizationIsometry (n : ℕ) (d : Fin n → ℝ) :
    (QuadraticMap.weightedSumSquares ℂ (fun p : Fin n ⊕ Fin n ↦ ((Sum.elim d d p : ℝ) : ℂ))) →qᵢ spinPolarizationForm n where
  toLinearMap := complexSpinPolarization n d
  map_app' := complexSpinPolarization_quadratic n d

def realSpinPolarizationClifford (n : ℕ) (d : Fin n → ℝ) :
    CliffordAlgebra (realUnitarySpinForm n d) →ₐ[ℝ] CliffordAlgebra (spinPolarizationForm n) :=
  ((CliffordAlgebra.map (complexSpinPolarizationIsometry n d)).restrictScalars ℝ).comp
    (complexifyCoordinateClifford (Sum.elim d d))

theorem realSpinPolarizationClifford_ι (n : ℕ) (d : Fin n → ℝ) (x : (Fin n ⊕ Fin n) → ℝ) :
    realSpinPolarizationClifford n d (CliffordAlgebra.ι (realUnitarySpinForm n d) x) =
      CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d (fun p ↦ (x p : ℂ))) := by
  change CliffordAlgebra.map (complexSpinPolarizationIsometry n d)
    (complexifyCoordinateClifford (Sum.elim d d) (CliffordAlgebra.ι (realUnitarySpinForm n d) x)) = _
  rw [complexifyCoordinateClifford_ι, CliffordAlgebra.map_apply_ι]
  rfl

/-- The actual original real Spin group maps into the polarized Clifford units. -/
def realSpinPolarizationUnits (n : ℕ) (d : Fin n → ℝ) :
    spinGroup (realUnitarySpinForm n d) →* (CliffordAlgebra (spinPolarizationForm n))ˣ :=
  (Units.map (realSpinPolarizationClifford n d).toMonoidHom).comp spinGroup.toUnits

def realSpinPolarizationNormalizer (n : ℕ) (d : Fin n → ℝ) :
    Subgroup (spinGroup (realUnitarySpinForm n d)) :=
  (cliffordAnnihilatorNormalizer n).comap (realSpinPolarizationUnits n d)

def realSpinPolarizationNormalizerHom (n : ℕ) (d : Fin n → ℝ) :
    realSpinPolarizationNormalizer n d →* cliffordAnnihilatorNormalizer n where
  toFun s := ⟨realSpinPolarizationUnits n d s.val, s.property⟩
  map_one' := Subtype.ext (map_one (realSpinPolarizationUnits n d))
  map_mul' s t := Subtype.ext (map_mul (realSpinPolarizationUnits n d) s.val t.val)

def realSpinVacuumCharacter (n : ℕ) (d : Fin n → ℝ) : realSpinPolarizationNormalizer n d →* ℂˣ :=
  (cliffordVacuumCharacter n).comp (realSpinPolarizationNormalizerHom n d)

theorem realSpinVacuumCharacter_scalar_neg_one (n : ℕ) (d : Fin n → ℝ)
    (s : realSpinPolarizationNormalizer n d)
    (hs : ((s : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) = -1) :
    (realSpinVacuumCharacter n d s : ℂ) = -1 := by
  apply cliffordVacuumCharacter_scalar_neg_one
  change realSpinPolarizationClifford n d
    ((s : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) = -1
  rw [hs, map_neg, map_one]

private theorem realUnitarySpinForm_basis (n : ℕ) (d : Fin n → ℝ) (i : Fin n) :
    realUnitarySpinForm n d (Pi.single (.inl i) 1) = d i := by
  rw [realUnitarySpinForm, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type]
  simp [Pi.single_apply, smul_eq_mul]

/-- The actual scalar minus one belongs to the real polarization subgroup. -/
def realSpinPolarizationDeck (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (hi : d i = 1 ∨ d i = -1) :
    realSpinPolarizationNormalizer n d := by
  let u : (Fin n ⊕ Fin n) → ℝ := Pi.single (.inl i) 1
  have hu : realUnitarySpinForm n d u = 1 ∨ realUnitarySpinForm n d u = -1 := by
    rw [show realUnitarySpinForm n d u = d i from realUnitarySpinForm_basis n d i]
    exact hi
  let z := spinScalarNegOne u hu
  refine ⟨z, ?_⟩
  have hz : realSpinPolarizationUnits n d z = (-1 : (CliffordAlgebra (spinPolarizationForm n))ˣ) := by
    apply Units.ext
    change realSpinPolarizationClifford n d (z : CliffordAlgebra (realUnitarySpinForm n d)) = -1
    rw [coe_spinScalarNegOne, map_neg, map_one]
  change realSpinPolarizationUnits n d z ∈ cliffordAnnihilatorNormalizer n
  rw [hz]
  constructor <;> intro w <;> exact ⟨w, by simp⟩

theorem realSpinVacuumCharacter_deck (n : ℕ) (d : Fin n → ℝ) (i : Fin n)
    (hi : d i = 1 ∨ d i = -1) :
    (realSpinVacuumCharacter n d (realSpinPolarizationDeck n d i hi) : ℂ) = -1 := by
  apply realSpinVacuumCharacter_scalar_neg_one
  rfl

end ClassicalFPP.SectionSix
