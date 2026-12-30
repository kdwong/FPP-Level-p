import ClassicalFPP.SectionFourPlaneDiscreteSeriesHermitian
import ClassicalFPP.SectionFourPlaneDiscreteSeriesMatrixCovariance
import ClassicalFPP.SectionFourPlaneDiscreteSeriesActualFiniteGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianHarishChandraModules

/-! Infinitesimal unitarity of the constructed plane Harish--Chandra module. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "𝔤₂" => GroupLieAlgebra I₂ (Matrix.GeneralLinearGroup (Fin 2) ℝ)

private local instance : Module ℝ planeDiscreteCarrier :=
  Module.restrictScalars ℝ ℂ planeDiscreteCarrier

private local instance : IsScalarTower ℝ ℂ planeDiscreteCarrier :=
  IsScalarTower.restrictScalars ℝ ℂ planeDiscreteCarrier

private theorem planeDiscretePairing_skew_combination (k : ℕ)
    (a c : ℂ) (hc : star c = -c) (v w : planeDiscreteCarrier) :
    planeDiscretePairing k
      ((a • planeDiscreteE k + star a • planeDiscreteF k +
          c • planeDiscreteH k) v) w +
      planeDiscretePairing k v
        ((a • planeDiscreteE k + star a • planeDiscreteF k +
          c • planeDiscreteH k) w) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    planeDiscretePairing_add_left, planeDiscretePairing_add_right,
    planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
    planeDiscretePairing_E_F, planeDiscretePairing_F_E,
    planeDiscretePairing_H, star_star, hc]
  ring

/-- The real trace-zero matrix is a conjugate pair of noncompact root
directions plus a purely imaginary multiple of the compact Cartan direction. -/
private theorem planeDiscrete_real_matrix_root_decomposition
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let a : ℂ := ((M 0 0 - M 1 1 : ℝ) : ℂ) / 2 -
      Complex.I * ((M 0 1 + M 1 0 : ℝ) : ℂ) / 2
    let c : ℂ := Complex.I * ((M 0 1 - M 1 0 : ℝ) : ℂ) / 2
    planeTracelessProjection (M.map (algebraMap ℝ ℂ)) =
      a • planeE + star a • planeF + c • planeH ∧ star c = -c := by
  dsimp
  constructor
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeTracelessProjection, planeE, planeF, planeH,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring

/-- The actual real plane action in the compact Cartan and the two
noncompact root directions. The scalar matrix acts by zero. -/
theorem planeDiscrete_realLie_eq (k : ℕ) (X : 𝔤₂) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := LieGroups.unitsLieAlgebraEquiv X
    let a : ℂ := ((M 0 0 - M 1 1 : ℝ) : ℂ) / 2 -
      Complex.I * ((M 0 1 + M 1 0 : ℝ) : ℂ) / 2
    let c : ℂ := Complex.I * ((M 0 1 - M 1 0 : ℝ) : ℂ) / 2
    realLieAction (planeDiscreteActualLieAction k) X =
      a • planeDiscreteE k + star a • planeDiscreteF k + c • planeDiscreteH k := by
  intro M a c
  have hM := (planeDiscrete_real_matrix_root_decomposition M).1
  change planeDiscreteLieAction k
    (planeTracelessProjection
      (generalLinearMatrixLieEquiv (I := Fin 2) (1 ⊗ₜ[ℝ] X))) = _
  rw [generalLinearMatrixLieEquiv_tmul, one_smul]
  change planeDiscreteLieAction k (planeTracelessProjection (M.map (algebraMap ℝ ℂ))) = _
  rw [hM]
  simp only [map_add, map_smul, planeDiscreteLieAction_E,
    planeDiscreteLieAction_F, planeDiscreteLieAction_H]
  rfl

/-- The constructed plane action is skew-adjoint on every real tangent
matrix, including the scalar direction. -/
theorem planeDiscrete_realLie_skew (k : ℕ)
    (X : 𝔤₂)
    (v w : planeDiscreteCarrier) :
    planeDiscretePairing k
      ((realLieAction (planeDiscreteActualLieAction k)) X v) w +
    planeDiscretePairing k v
      ((realLieAction (planeDiscreteActualLieAction k)) X w) = 0 := by
  have hc := (planeDiscrete_real_matrix_root_decomposition (LieGroups.unitsLieAlgebraEquiv X)).2
  rw [planeDiscrete_realLie_eq]
  exact planeDiscretePairing_skew_combination k _ _ hc v w

/-- For positive lowest weight, the constructed two-string representation
is unitarizable for the actual orthogonal compact group and the real
general-linear Lie algebra. -/
theorem planeDiscrete_isUnitarizable (k : ℕ) (hk : 0 < k) :
    IsUnitarizable (planeDiscreteCompactAction k hk)
      (realLieAction (planeDiscreteActualLieAction k)) := by
  refine ⟨planeDiscreteInnerCore k hk, ?_, ?_⟩
  · intro g v w
    exact planeDiscretePairing_compact_invariant k hk g v w
  · intro X v w
    exact planeDiscrete_realLie_skew k X v w

/-- On every complexification of the original orthogonal plane group,
the algebraic action extending the compact action is unique and the
resulting Harish–Chandra module is unitarizable. -/
theorem planeDiscrete_isUnitarizableHarishChandra
    (A : ComplexifiedPair
      (IC := 𝓘(ℝ, planeOriginalPlaneCompactModel)) (IG := I₂)
      planeOriginalPlaneCompact.subtype)
    (k : ℕ) (hk : 0 < k) :
    ∃! π : Representation ℂ A.K planeDiscreteCarrier,
      IsUnitarizableHarishChandraModule A.pair A.r π (planeDiscreteActualLieAction k) ∧
      π.comp A.r = planeDiscreteCompactAction k hk := by
  obtain ⟨π,⟨hπ,he⟩,hu⟩ := planeDiscreteActual_unique_algebraic_action A k hk
  refine ⟨π,⟨⟨hπ,?_⟩,he⟩,fun ρ hρ ↦ hu ρ ⟨hρ.1.1,hρ.2⟩⟩
  rw [he]
  exact planeDiscrete_isUnitarizable k hk

end ClassicalFPP.SectionFour.RealPlane
