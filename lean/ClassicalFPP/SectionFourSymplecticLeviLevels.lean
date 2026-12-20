import ClassicalFPP.SectionFourSymplecticLeviLie
import ClassicalFPP.SectionSixUnitaryGroupBlocks

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "C" => Matrix I I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℝ
local notation "spR" => LieAlgebra.Symplectic.sp I ℝ

def signedWeightedSymplecticRotation (ε c : I → ℝ) : M :=
  weightedRotation (fun i ↦ ε i * c i)

theorem signatureConjugation_weightedRotation (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) :
    signatureConjugation ε hε (weightedRotation c) = signedWeightedSymplecticRotation ε c := by
  change Matrix.fromBlocks 1 0 0 (Matrix.diagonal ε) *
    Matrix.fromBlocks 0 (-Matrix.diagonal c) (Matrix.diagonal c) 0 *
      Matrix.fromBlocks 1 0 0 (Matrix.diagonal ε) =
    Matrix.fromBlocks 0 (-Matrix.diagonal (fun i ↦ ε i * c i))
      (Matrix.diagonal (fun i ↦ ε i * c i)) 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

theorem signedComplexRealification_weighted_commute_iff (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (X : C) :
    Commute (signedComplexRealification ε hε X) (signedWeightedSymplecticRotation ε c) ↔
      Commute X (complexRotationDiagonal c) := by
  rw [← signatureConjugation_weightedRotation ε hε c]
  change Commute (signatureConjugation ε hε (complexMatrixRealification X))
    (signatureConjugation ε hε (weightedRotation c)) ↔ _
  change signatureConjugation ε hε (complexMatrixRealification X) *
      signatureConjugation ε hε (weightedRotation c) =
    signatureConjugation ε hε (weightedRotation c) *
      signatureConjugation ε hε (complexMatrixRealification X) ↔ _
  rw [← map_mul, ← map_mul, (signatureConjugation ε hε).injective.eq_iff]
  exact realification_commute_weightedRotation_iff c X

/-- Positive rotation levels force the original centralizer to have the
same complex defining coordinates, retaining the assigned level of every axis. -/
theorem exists_signedWeightedComplexRealification (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (M₀ : M) (hM : Commute M₀ (signedWeightedSymplecticRotation ε c)) :
    ∃ X : C, signedComplexRealification ε hε X = M₀ ∧ Commute X (complexRotationDiagonal c) := by
  let e := signatureConjugation ε hε
  have heH : e (signedWeightedSymplecticRotation ε c) = weightedRotation c := by
    rw [← signatureConjugation_weightedRotation ε hε c]
    exact signatureConjugation_involutive ε hε (weightedRotation c)
  have hw := hM.map e.toAlgHom.toMonoidHom
  change Commute (e M₀) (e (signedWeightedSymplecticRotation ε c)) at hw
  rw [heH] at hw
  obtain ⟨X, hX⟩ := exists_realification_of_commute_J (e M₀)
    (commute_weightedRotation_implies_commute_J c hc (e M₀) hw)
  have hreal : signedComplexRealification ε hε X = M₀ := by
    change e (complexMatrixRealification X) = M₀
    rw [hX]
    exact signatureConjugation_involutive ε hε M₀
  refine ⟨X, hreal, ?_⟩
  apply (signedComplexRealification_weighted_commute_iff ε hε c X).mp
  rwa [hreal]

def symplecticMatrixCentralizerGroup (H : M) : Subgroup (Matrix.symplecticGroup I ℝ) :=
  (unitsCentralizer H).comap (Matrix.symplecticGroup I ℝ).subtype.toHomUnits

abbrev signedWeightedSymplecticCentralizerGroup (ε c : I → ℝ) :=
  symplecticMatrixCentralizerGroup (signedWeightedSymplecticRotation ε c)

def signedWeightedUnitarySymplecticHom (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) :
    unitaryWeightedGroup (Matrix.diagonal ε) c →* signedWeightedSymplecticCentralizerGroup ε c where
  toFun g := ⟨⟨signedComplexRealification ε hε (g.val : C),
    (signedComplexRealification_symplectic_iff ε hε _).mpr g.property.1⟩,
    (signedComplexRealification_weighted_commute_iff ε hε c _).mpr g.property.2⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (signedComplexRealification ε hε)))
  map_mul' g h := Subtype.ext (Subtype.ext
    (map_mul (signedComplexRealification ε hε) (g.val : C) (h.val : C)))

theorem signedWeightedUnitarySymplecticHom_bijective (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    Function.Bijective (signedWeightedUnitarySymplecticHom ε hε c) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    exact signedComplexRealification_injective ε hε
      (congrArg (fun a : signedWeightedSymplecticCentralizerGroup ε c ↦ a.val.val) he)
  · intro g
    obtain ⟨X, hX, hcX⟩ := exists_signedWeightedComplexRealification ε hε c hc g.val.val g.property
    obtain ⟨Y, hY, _⟩ := exists_signedWeightedComplexRealification ε hε c hc
      (g⁻¹).val.val (g⁻¹).property
    have hXY : X * Y = 1 := by
      apply signedComplexRealification_injective ε hε
      rw [map_mul, map_one, hX, hY]
      exact congrArg (fun a : signedWeightedSymplecticCentralizerGroup ε c ↦ a.val.val)
        (mul_inv_cancel g)
    have hYX : Y * X = 1 := by
      apply signedComplexRealification_injective ε hε
      rw [map_mul, map_one, hX, hY]
      exact congrArg (fun a : signedWeightedSymplecticCentralizerGroup ε c ↦ a.val.val)
        (inv_mul_cancel g)
    let u : Cˣ := ⟨X, Y, hXY, hYX⟩
    have hu : u ∈ unitaryWeightedGroup (Matrix.diagonal ε) c := by
      refine ⟨?_, hcX⟩
      apply (signedComplexRealification_symplectic_iff ε hε X).mp
      rw [hX]
      exact g.val.property
    exact ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext hX)⟩

def signedWeightedUnitarySymplecticEquiv (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    unitaryWeightedGroup (Matrix.diagonal ε) c ≃* signedWeightedSymplecticCentralizerGroup ε c :=
  MulEquiv.ofBijective (signedWeightedUnitarySymplecticHom ε hε c)
    (signedWeightedUnitarySymplecticHom_bijective ε hε c hc)

def signedWeightedSymplecticLeviLie (ε c : I → ℝ) : LieSubalgebra ℝ spR :=
  (realMatrixCentralizer (signedWeightedSymplecticRotation ε c)).comap (spR).incl

def signedWeightedUnitarySymplecticLieHom (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) :
    unitaryWeightedCentralizer (Matrix.diagonal ε) c →ₗ⁅ℝ⁆ signedWeightedSymplecticLeviLie ε c where
  toFun X := ⟨⟨signedComplexRealification ε hε X.val,
      (signedComplexRealification_lie_iff ε hε X.val).mpr X.property.1⟩, by
    change signedWeightedSymplecticRotation ε c * signedComplexRealification ε hε X.val -
      signedComplexRealification ε hε X.val * signedWeightedSymplecticRotation ε c = 0
    apply sub_eq_zero.mpr
    apply Eq.symm
    apply (signedComplexRealification_weighted_commute_iff ε hε c X.val).mpr
    exact (sub_eq_zero.mp (show complexRotationDiagonal c * X.val -
      X.val * complexRotationDiagonal c = 0 from X.property.2)).symm⟩
  map_add' X Y := Subtype.ext (Subtype.ext (map_add (signedComplexRealification ε hε) X.val Y.val))
  map_smul' a X := Subtype.ext (Subtype.ext (map_smul (signedComplexRealification ε hε) a X.val))
  map_lie' {X Y} := Subtype.ext (Subtype.ext
    ((signedComplexRealification ε hε).toLieHom.map_lie X.val Y.val))

theorem signedWeightedUnitarySymplecticLieHom_bijective (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    Function.Bijective (signedWeightedUnitarySymplecticLieHom ε hε c) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    exact signedComplexRealification_injective ε hε
      (congrArg (fun a : signedWeightedSymplecticLeviLie ε c ↦ a.val.val) h)
  · intro M₀
    have hw : Commute M₀.val.val (signedWeightedSymplecticRotation ε c) :=
      (sub_eq_zero.mp (show signedWeightedSymplecticRotation ε c * M₀.val.val -
        M₀.val.val * signedWeightedSymplecticRotation ε c = 0 from M₀.property)).symm
    obtain ⟨X, hX, hcX⟩ := exists_signedWeightedComplexRealification ε hε c hc M₀.val.val hw
    have hU : X ∈ unitaryWeightedCentralizer (Matrix.diagonal ε) c := by
      refine ⟨?_, ?_⟩
      · apply (signedComplexRealification_lie_iff ε hε X).mp
        rw [hX]
        exact M₀.val.property
      · exact sub_eq_zero.mpr hcX.eq.symm
    exact ⟨⟨X, hU⟩, Subtype.ext (Subtype.ext hX)⟩

def signedWeightedUnitarySymplecticLieEquiv (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    unitaryWeightedCentralizer (Matrix.diagonal ε) c ≃ₗ⁅ℝ⁆ signedWeightedSymplecticLeviLie ε c :=
  LieEquiv.ofBijective (signedWeightedUnitarySymplecticLieHom ε hε c)
    (signedWeightedUnitarySymplecticLieHom_bijective ε hε c hc)

end ClassicalFPP.SectionFour
