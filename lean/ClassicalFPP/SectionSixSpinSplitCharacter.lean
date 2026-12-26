import ClassicalFPP.SectionSixSpinHalfDeterminant
import ClassicalFPP.SectionSixUnitarySplitTorus
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Continuity of the actual half-determinant and its triviality on the
connected lift of the positive real split torus. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups Topology
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private def spinExteriorAugmentation (n : ℕ) : ExteriorAlgebra ℂ (Fin n → ℂ) →ₐ[ℂ] ℂ :=
  CliffordAlgebra.lift (0 : QuadraticForm ℂ (Fin n → ℂ)) ⟨0, fun v ↦ by simp⟩

private def spinCliffordVacuumEvaluation (n : ℕ) :
    CliffordAlgebra (spinPolarizationForm n) →ₗ[ℂ] ℂ where
  toFun a := spinExteriorAugmentation n (spinPolarizationCliffordAction n a 1)
  map_add' a b := by simp [LinearMap.add_apply]
  map_smul' c a := by simp

private def realSpinVacuumFunctional (n : ℕ) (d : Fin n → ℝ) :
    CliffordAlgebra (realUnitarySpinForm n d) →ₗ[ℝ] ℂ :=
  ((spinCliffordVacuumEvaluation n).restrictScalars ℝ).comp
    (realSpinPolarizationClifford n d).toLinearMap

section Continuity
variable (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1)
  [TopologicalSpace (CliffordAlgebra (realUnitarySpinForm n d))]
  [IsModuleTopology ℝ (CliffordAlgebra (realUnitarySpinForm n d))]

theorem realSpinUnitaryVacuumCharacter_continuous :
    Continuous (fun s : realSpinUnitaryPullback n d ↦ (realSpinUnitaryVacuumCharacter n d hd s : ℂ)) := by
  letI : FiniteDimensional ℝ (CliffordAlgebra (realUnitarySpinForm n d)) :=
    finiteDimensional_cliffordAlgebra _
  change Continuous (fun s : realSpinUnitaryPullback n d ↦
    realSpinVacuumFunctional n d ((s.val : spinGroup (realUnitarySpinForm n d)) :
      CliffordAlgebra (realUnitarySpinForm n d)))
  exact (IsModuleTopology.continuous_of_linearMap (realSpinVacuumFunctional n d)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

theorem realSpinHalfDeterminant_continuous :
    Continuous (fun s : realSpinUnitaryPullback n d ↦ (realSpinHalfDeterminant n d hd s : ℂ)) := by
  change Continuous (fun s : realSpinUnitaryPullback n d ↦
    (realSpinUnitaryVacuumCharacter n d hd s : ℂ)⁻¹)
  exact (realSpinUnitaryVacuumCharacter_continuous n d hd).inv₀ (fun s ↦ Units.ne_zero _)

end Continuity

private theorem positiveSplitDiagonalUnits_add (n : ℕ) (t u : Fin n → ℝ) :
    positiveSplitDiagonalUnits (t + u) = positiveSplitDiagonalUnits t * positiveSplitDiagonalUnits u := by
  apply Units.ext
  change Matrix.diagonal (fun i ↦ Complex.exp ((t i + u i : ℝ) : ℂ)) =
    Matrix.diagonal (fun i ↦ Complex.exp (t i : ℂ)) * Matrix.diagonal (fun i ↦ Complex.exp (u i : ℂ))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Complex.ofReal_add, Complex.exp_add]

private theorem positiveSplitDiagonalUnits_zero (n : ℕ) :
    positiveSplitDiagonalUnits (0 : Fin n → ℝ) = 1 := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin n ↦ Complex.exp (0 : ℂ)) = 1
  rw [Complex.exp_zero, Matrix.diagonal_one]

private theorem positiveSplitDiagonalUnits_neg (n : ℕ) (t : Fin n → ℝ) :
    positiveSplitDiagonalUnits (-t) = (positiveSplitDiagonalUnits t)⁻¹ := by
  apply Units.ext
  change Matrix.diagonal (fun i ↦ Complex.exp ((-t i : ℝ) : ℂ)) =
    Matrix.diagonal (fun i ↦ Complex.exp (-(t i : ℂ)))
  congr 1
  funext i
  rw [Complex.ofReal_neg]

/-- The positive split torus in the actual ordinary unitary group,
specified in a paired split basis. -/
def unitaryPositiveSplitTorus (n : ℕ) (d : Fin n → ℝ)
    (S : (Matrix (Fin n) (Fin n) ℂ)ˣ) (r : Fin n → Fin n) :
    Subgroup (unitarySignatureGroup (Matrix.diagonal d)) where
  carrier g := ∃ t : Fin n → ℝ, (∀ i, t (r i) = -t i) ∧ g.val = positiveSplitTorusUnits S t
  one_mem' := by
    refine ⟨0, by simp, ?_⟩
    change (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) = S * positiveSplitDiagonalUnits 0 * S⁻¹
    rw [positiveSplitDiagonalUnits_zero, mul_one, mul_inv_cancel]
  mul_mem' := by
    intro g h hg hh
    obtain ⟨t, ht, he⟩ := hg
    obtain ⟨u, hu, hf⟩ := hh
    refine ⟨t + u, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, ht, hu, neg_add]
    · change g.val * h.val = S * positiveSplitDiagonalUnits (t + u) * S⁻¹
      rw [he, hf, positiveSplitDiagonalUnits_add]
      simp [positiveSplitTorusUnits, mul_assoc]
  inv_mem' := by
    intro g hg
    obtain ⟨t, ht, he⟩ := hg
    refine ⟨-t, ?_, ?_⟩
    · intro i
      simp only [Pi.neg_apply, ht, neg_neg]
    · change g.val⁻¹ = S * positiveSplitDiagonalUnits (-t) * S⁻¹
      rw [he, positiveSplitDiagonalUnits_neg]
      simp [positiveSplitTorusUnits, mul_inv_rev, mul_assoc]

def realSpinPositiveSplitPullback (n : ℕ) (d : Fin n → ℝ)
    (S : (Matrix (Fin n) (Fin n) ℂ)ˣ) (r : Fin n → Fin n) :
    Subgroup (realSpinUnitaryPullback n d) :=
  (unitaryPositiveSplitTorus n d S r).comap (realSpinUnitaryProjection n d)

theorem realSpinHalfDeterminant_connected_positive_split (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1)
    [TopologicalSpace (CliffordAlgebra (realUnitarySpinForm n d))]
    [IsModuleTopology ℝ (CliffordAlgebra (realUnitarySpinForm n d))]
    (S : (Matrix (Fin n) (Fin n) ℂ)ˣ) (r : Fin n → Fin n) (hr : Function.Involutive r)
    (s : realSpinPositiveSplitPullback n d S r)
    (hs : s ∈ connectedComponent (1 : realSpinPositiveSplitPullback n d S r)) :
    (realSpinHalfDeterminant n d hd s.val : ℂ) = 1 := by
  let f : realSpinPositiveSplitPullback n d S r → ℂ :=
    fun g ↦ realSpinHalfDeterminant n d hd g.val
  have hc : Continuous f := (realSpinHalfDeterminant_continuous n d hd).comp continuous_subtype_val
  have hroot (g : realSpinPositiveSplitPullback n d S r) : f g = 1 ∨ f g = -1 := by
    have hsq := realSpinHalfDeterminant_square n d hd g.val
    obtain ⟨t, ht, he⟩ := g.property
    have hdet : ((realSpinUnitaryProjection n d g.val).val : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
      rw [he]
      exact positiveSplitTorus_det_one S r hr t ht
    rw [hdet] at hsq
    exact sq_eq_one_iff.mp hsq
  have hmap : Set.MapsTo f (connectedComponent (1 : realSpinPositiveSplitPullback n d S r))
      ({1, -1} : Set ℂ) := by
    intro g _
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hroot g
  have hdiscrete : IsDiscrete ({1, -1} : Set ℂ) := (Set.toFinite _).isDiscrete
  have heq := isPreconnected_connectedComponent.constant_of_mapsTo hdiscrete hc.continuousOn
    hmap hs (mem_connectedComponent : (1 : realSpinPositiveSplitPullback n d S r) ∈ connectedComponent 1)
  change (realSpinHalfDeterminant n d hd s.val : ℂ) =
    (realSpinHalfDeterminant n d hd (1 : realSpinUnitaryPullback n d) : ℂ) at heq
  simpa only [map_one, Units.val_one] using heq

end ClassicalFPP.SectionSix
