import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.SplitAdjointParabolic

/-! Transport of the Section 4 split parabolic in symplectic matrix coordinates. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open ClassicalFPP.SectionFour
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

section SplitParabolic

variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]

local notation "wt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- An adjoint eigenvector has zero entries away from the corresponding
weight differences. -/
theorem splitAdjointEigenvector_entry_eq_zero
    (Φ : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ) (H : g) (d : I → ℝ)
    (hBracket : ∀ (v : g) (i j : I ⊕ I),
      (Φ ⁅H, v⁆).val i j = ((wt d i - wt d j : ℝ) : ℂ) * (Φ v).val i j)
    (v : g) (r : ℝ)
    (hv : ⁅H, v⁆ = (r : ℂ) • v) (i j : I ⊕ I)
    (hne : wt d i - wt d j ≠ r) : (Φ v).val i j = 0 := by
  have he := congrArg (fun z : g ↦ (Φ z).val i j) hv
  rw [hBracket v, map_smul] at he
  change ((wt d i - wt d j : ℝ) : ℂ) * (Φ v).val i j =
    (r : ℂ) * (Φ v).val i j at he
  have hz : (((wt d i - wt d j : ℝ) : ℂ) - (r : ℂ)) * (Φ v).val i j = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun h ↦ hne (Complex.ofReal_injective h)))

/-- The symplectic coordinate equivalence identifies the nonnegative adjoint
algebra with the split parabolic of Section 4. -/
theorem nonnegativeAdjoint_mem_iff_splitParabolicMatrix
    (Φ : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ) (H : g) (d : I → ℝ)
    (hBracket : ∀ (v : g) (i j : I ⊕ I),
      (Φ ⁅H, v⁆).val i j = ((wt d i - wt d j : ℝ) : ℂ) * (Φ v).val i j)
    (v : g) :
    v ∈ nonnegativeAdjointSubalgebra H ↔
      Φ v ∈ SectionFour.lemma47SplitParabolicMatrixLie (S := ℂ) d := by
  constructor
  · intro hv
    induction hv using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact LieSubalgebra.add_mem _ hu hv
    | mem r v hv =>
      intro i j hij
      apply splitAdjointEigenvector_entry_eq_zero Φ H d hBracket v r.val (Module.End.mem_eigenspace_iff.mp hv) i j
      have hlt : wt d i < wt d j := neg_lt_neg_iff.mp hij
      linarith [r.property]
  · intro hv
    let Y (r : ℝ) : g := Φ.symm
      (SectionFour.lemma47MatrixSplitComponent d r (Φ v))
    have hSum : (∑ r ∈ SectionFour.lemma47MatrixSplitDegrees d, Y r) = v := by
      change (∑ r ∈ SectionFour.lemma47MatrixSplitDegrees d,
        Φ.symm (SectionFour.lemma47MatrixSplitComponent d r (Φ v))) = v
      rw [← map_sum Φ.symm, SectionFour.lemma47MatrixSplitComponent_sum,
        Φ.symm_apply_apply]
    rw [← hSum]
    apply Submodule.sum_mem
    intro r _
    by_cases hr : 0 ≤ r
    · apply Submodule.mem_iSup_of_mem ⟨r, hr⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply Φ.injective
      apply Subtype.ext
      ext i j
      change (Φ ⁅H, Y r⁆).val i j = (Φ ((r : ℂ) • Y r)).val i j
      rw [hBracket, map_smul]
      change ((wt d i - wt d j : ℝ) : ℂ) * (Φ (Y r)).val i j =
        (r : ℂ) * (Φ (Y r)).val i j
      dsimp only [Y]
      rw [Φ.apply_symm_apply, SectionFour.lemma47MatrixSplitComponent_apply]
      split
      · have he : wt d i - wt d j = r := by assumption
        rw [he]
      · rw [mul_zero, mul_zero]
    · have hzero : Y r = 0 := by
        apply Φ.injective
        apply Subtype.ext
        ext i j
        change (Φ (Φ.symm (SectionFour.lemma47MatrixSplitComponent d r (Φ v)))).val i j =
          (Φ (0 : g)).val i j
        rw [Φ.apply_symm_apply, map_zero, SectionFour.lemma47MatrixSplitComponent_apply]
        split
        · have he : wt d i - wt d j = r := by assumption
          have hp : (Φ v).val.BlockTriangular (fun i ↦ -wt d i) := hv
          exact hp (i := i) (j := j) (by linarith)
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _

end SplitParabolic

end ClassicalFPP.SectionFive
