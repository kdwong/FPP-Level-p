import ClassicalFPP.SectionFiveMinusculeIndependentLines
import ClassicalFPP.CyclicWeightLineIrreducible
import ClassicalFPP.SectionFiveQuaternionicCompactHighestSpace
import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence

/-! The actual highest line generates an irreducible constituent for the independent long-root factors. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped DirectSum TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- The differentiated original compact action restricted to its independent long-root factors. -/
def quaternionicIndependentCompactLieAction (r : ℕ)
    (η : CompactType (quaternionicCompactCoordinateAlgebra r)) :
    (⨁ _ : Fin r, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ (Fin η.dim → ℂ) :=
  letI := η.action
  ((lieAction (Fin η.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv r).symm.toLieHom).comp
    minusculeIndependentLinesLieHom

/-- In an original compact type, its prescribed highest-character line
generates an irreducible constituent for all independent long-root factors. -/
theorem originalCompactType_independentLines_constituent
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (β : Fin (n + 1) → ℤ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (β i : ℂ)))) :
    let d := quaternionicIndependentCompactLieAction (n + 1) η
    letI : LieRingModule (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieModule.compLieHom _ d
    ∃ u : Fin η.dim → ℂ, u ≠ 0 ∧ u ∈ quaternionicCompactDiagonalWeightSpace (n + 1) η.action β ∧
      LieModule.IsIrreducible ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (LieSubmodule.lieSpan ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) {u}) := by
  let V := Fin η.dim → ℂ
  let g := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
  let a := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let G := ⨁ _ : Fin (n + 1), a
  letI := η.action
  let e := (lieAction V).comp (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
  letI : LieRingModule g V := LieRingModule.compLieHom V e
  letI : LieModule ℂ g V := LieModule.compLieHom V e
  let d := quaternionicIndependentCompactLieAction (n + 1) η
  letI : LieRingModule G V := LieRingModule.compLieHom V d
  letI : LieModule ℂ G V := LieModule.compLieHom V d
  obtain ⟨u, hu⟩ := hη
  let H : Fin (n + 1) → G := fun i ↦
    DirectSum.of (fun _ : Fin (n + 1) ↦ a) i (TauCeti.slFinTwoBasis ℂ 2)
  have hH (i : Fin (n + 1)) (w : V) :
      ⁅H i, w⁆ = quaternionicCompactMatrixAction (n + 1) η.action
        (minusculeDiagonal (Pi.single i 1)).val w := by
    change e (minusculeIndependentLinesLieHom (H i)) w = _
    rw [minusculeIndependentLinesLieHom_of, minusculeLineLieHom_basis]
    rfl
  have huD (i : Fin (n + 1)) :
      quaternionicCompactMatrixAction (n + 1) η.action
        (minusculeDiagonal (Pi.single i 1)).val u = (β i : ℂ) • u := by
    have hi := (LieModule.mem_weightSpace _ _).mp hu.2.1 (minusculeDiagonal (Pi.single i 1))
    change e (minusculeDiagonal (Pi.single i 1)).val u =
      minusculeRowWeight (fun i ↦ (β i : ℂ)) (minusculeDiagonal (Pi.single i 1)) • u at hi
    change e (minusculeDiagonal (Pi.single i 1)).val u = (β i : ℂ) • u
    simpa [minusculeRowWeight_diagonal, Pi.single_apply] using hi
  have hline (w : V) (hw : ∀ i, ⁅H i, w⁆ = (β i : ℂ) • w) :
      ∃ c : ℂ, w = c • u := by
    have hm : w ∈ quaternionicCompactDiagonalWeightSpace (n + 1) η.action β :=
      (mem_quaternionicCompactDiagonalWeightSpace (n + 1) η.action β w).mpr
        (fun i ↦ (hH i w).symm.trans (hw i))
    rw [originalCompactType_highest_torusSpace_eq_span n η β u hu] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  have hred : TauCeti.HasInvariantOutsideIrreducible ℂ G :=
    hasInvariantOutsideIrreducible_finiteDirectSum (fun _ : Fin (n + 1) ↦ a)
      (fun _ ↦ TauCeti.hasInvariantOutsideIrreducible_of_toLieSubalgebra_eq_top
        (t := TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))
        (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
          (zero_ne_one : (0 : Fin 2) ≠ 1)))
  refine ⟨u, hu.1, (mem_quaternionicCompactDiagonalWeightSpace (n + 1) η.action β u).mpr huD, ?_⟩
  exact lieSpan_irreducible_of_joint_weight_line hred H (fun i ↦ (β i : ℂ)) u hu.1
    (fun i ↦ (hH i u).trans (huD i)) hline

end ClassicalFPP.SectionFive
