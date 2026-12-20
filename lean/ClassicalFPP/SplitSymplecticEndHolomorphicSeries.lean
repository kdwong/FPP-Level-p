import ClassicalFPP.SplitSymplecticEndLowestTypeMultiplicity
import ClassicalFPP.SplitSymplecticEndRealCompact

/-!
# The published holomorphic discrete series in the complementary symplectic factor

For positive rank `m`, Asgari--Schmidt, *Siegel modular forms and
representations*, Section 3.5, construct the holomorphic discrete series of
`Sp(2m, ℝ)` with Harish--Chandra parameter `(m, ..., 1)` and lowest `U(m)`
type `det^(m+1)`. Their construction writes its Harish--Chandra module as
the module generated from the lowest vector by the positive noncompact
root spaces. Thus its determinant eigenspace is exactly the lowest line.

The existence and these lowest-type properties are recorded below as one
external result. No assertion about the symplectic end transition or its
normalized intertwining operator is included in this result.
-/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace ClassicalFPP.SplitSymplecticEnd

/-- The standard inclusion `U(m) → Sp(2m, ℝ)` in realified coordinates. -/
def endUnitarySymplecticHom (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ →* Matrix.symplecticGroup (Fin m) ℝ :=
  (symplecticOrthogonalSubgroup (Fin m)).subtype.comp
    (endUnitaryRealCompactHom (I := Fin m))

theorem endUnitarySymplecticHom_matrix (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (endUnitarySymplecticHom m U).val = complexMatrixRealification U.val := rfl

/-- A holomorphic discrete series of `Sp(2m, ℝ)` with its distinguished
lowest determinant line. -/
structure EndHolomorphicDiscreteSeries (m : ℕ) where
  Carrier : Type
  addCommGroup : AddCommGroup Carrier
  module : letI := addCommGroup; Module ℂ Carrier
  action : letI := addCommGroup; letI := module;
    Representation ℂ (Matrix.symplecticGroup (Fin m) ℝ) Carrier
  lowest : Carrier
  lowest_ne : lowest ≠ 0
  lowest_det : letI := addCommGroup; letI := module;
    ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      (action.comp (endUnitarySymplecticHom m)) U lowest =
        U.val.det ^ (m + 1) • lowest
  lowest_line : letI := addCommGroup; letI := module;
    Module.finrank ℂ
      (endDeterminantWeightSpace (m + 1)
        (action.comp (endUnitarySymplecticHom m))) = 1

/-- External existence and lowest-type characterization from Asgari--Schmidt,
Section 3.5, specialized to weight `m+1 > m`. -/
axiom exists_endHolomorphicDiscreteSeries (m : ℕ) (hm : 0 < m) :
    Nonempty (EndHolomorphicDiscreteSeries m)

/-- The published holomorphic discrete series gives multiplicity one for both
compact types in the symplectic end induction. -/
theorem exists_endHolomorphicSeries_compact_occurrences (m : ℕ) (hm : 0 < m) :
    let D := Classical.choice (exists_endHolomorphicDiscreteSeries m hm)
    letI : AddCommGroup D.Carrier := D.addCommGroup
    letI : Module ℂ D.Carrier := D.module
    let ρ := D.action.comp (endUnitarySymplecticHom m)
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ)
        (Matrix.unitaryGroup (Unit ⊕ Fin m) ℂ),
      letI := c
      ∃ hLie : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
          (Matrix.unitaryGroup (Unit ⊕ Fin m) ℂ),
        letI := hLie
        let Iₖ := 𝓘(ℝ, Fin d → ℝ)
        (∃ S : (endCompactSourceRepresentation (I := Unit ⊕ Fin m) (m + 1)).IntertwiningMap
            (smoothLocallyFinitePart Iₖ
              (coind endCompactIntersectionInclusion (endCompactFibreRepresentation m ρ))).toRepresentation,
          S ≠ 0 ∧ ∀ w, (S w).val.val 1 = w (Sum.inl ()) • D.lowest) ∧
        (∃ T : (endCompactTargetRepresentation (I := Unit ⊕ Fin m) (m + 1)).IntertwiningMap
            (smoothLocallyFinitePart Iₖ
              (coind endCompactIntersectionInclusion (endCompactFibreRepresentation m ρ))).toRepresentation,
          T ≠ 0 ∧ ∀ w, (T w).val.val 1 = w (Sum.inl ()) • D.lowest) ∧
        Module.finrank ℂ ((endCompactSourceRepresentation (I := Unit ⊕ Fin m) (m + 1)).IntertwiningMap
          (smoothLocallyFinitePart Iₖ
            (coind endCompactIntersectionInclusion (endCompactFibreRepresentation m ρ))).toRepresentation) = 1 ∧
        Module.finrank ℂ ((endCompactTargetRepresentation (I := Unit ⊕ Fin m) (m + 1)).IntertwiningMap
          (smoothLocallyFinitePart Iₖ
            (coind endCompactIntersectionInclusion (endCompactFibreRepresentation m ρ))).toRepresentation) = 1 := by
  let D := Classical.choice (exists_endHolomorphicDiscreteSeries m hm)
  letI : AddCommGroup D.Carrier := D.addCommGroup
  letI : Module ℂ D.Carrier := D.module
  exact exists_end_smooth_compact_occurrences_of_weightSpace_finrank_one
    m (D.action.comp (endUnitarySymplecticHom m)) D.lowest D.lowest_ne
    D.lowest_det D.lowest_line

end ClassicalFPP.SplitSymplecticEnd
