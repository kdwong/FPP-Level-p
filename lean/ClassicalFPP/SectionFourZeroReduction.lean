import AlgebraicFPP.HCForms
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionThreeGoodRangeRealization
import ClassicalFPP.SectionFourSymplecticRadical

/-! The properness and selected-induction contradiction in Proposition 4.3.
The zero-chain signature transfer and construction of the selected segment
datum are separate assertions, not hypotheses silently declared proved here. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra
open scoped TensorProduct Classical

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem symplectic_segment_long_root {I : Type*} [Fintype I] [DecidableEq I]
    (S : Set I) (i : I) (hi : i ∈ S) :
    ∃ X : LieAlgebra.Symplectic.sp I ℂ, X ≠ 0 ∧
      ⁅symplecticLevi (Matrix.diagonal (fun j ↦ if j ∈ S then (1 : ℂ) else 0)), X⁆ =
        (2 : ℂ) • X := by
  refine ⟨symplecticUpper (symmetricRoot i i), symplecticUpper_root_ne_zero i i, ?_⟩
  simpa only [if_pos hi, one_add_one_eq_two] using
    symplecticUpper_root_weight (fun j ↦ if j ∈ S then (1 : ℂ) else 0) i i

/-- A nonempty unitary segment has a nonzero positive adjoint eigenspace,
including when the segment is the whole index set. -/
theorem symplectic_segment_positive_eigenspace_nonzero
    {I : Type*} [Fintype I] [DecidableEq I] (S : Set I) (hS : S.Nonempty) :
    Module.End.eigenspace
      (LieAlgebra.ad ℂ (LieAlgebra.Symplectic.sp I ℂ)
        (symplecticLevi (Matrix.diagonal (fun j ↦ if j ∈ S then (1 : ℂ) else 0))))
      (2 : ℂ) ≠ ⊥ := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨X, hX, hweight⟩ := symplectic_segment_long_root S i hi
  intro hz
  have hx : X ∈ Module.End.eigenspace
      (LieAlgebra.ad ℂ (LieAlgebra.Symplectic.sp I ℂ)
        (symplecticLevi (Matrix.diagonal (fun j ↦ if j ∈ S then (1 : ℂ) else 0))))
      (2 : ℂ) := Module.End.mem_eigenspace_iff.mpr hweight
  rw [hz] at hx
  exact hX hx

universe u w

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {X : HC.{u} ρP.pair}

/-- The last contradiction in Proposition 4.3 uses an actual selected
constituent and gives a proper cohomological realization if every zero-block
exponent is low. The conclusions of good-range irreducibility are retained. -/
theorem zero_exponent_high_of_no_proper_weaklyGood_realization
    (D : ABPTV.SelectedCohomologicalDatum Q X)
    {κ : Type w} [Fintype κ]
    (C : SectionThree.ClassicalSegmentCoordinates Q D.parameter κ)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (hIrred : SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X)
    (hsegment : C.segment.Nonempty)
    {ℓ h : ℝ} (hh : 0 < h) (hlh : ℓ < h)
    {Z : Type*} (exponent : Z → ℝ)
    (hgap : ∀ z, exponent z ≤ ℓ ∨ h ≤ exponent z)
    (hhigh : ∀ i ∈ C.segment, h ≤ (C.basis.repr (D.parameter + Q.rhoU) i).re)
    (hremaining : ∀ j ∉ C.segment,
      |(C.basis.repr (D.parameter + Q.rhoU) j).re| ≤ ℓ ∨
        ∃ z, |(C.basis.repr (D.parameter + Q.rhoU) j).re| = exponent z) :
    ∃ z, h ≤ exponent z := by
  by_contra hn
  have hzero (z : Z) : exponent z ≤ ℓ := (hgap z).resolve_right (fun hz ↦ hn ⟨z, hz⟩)
  have hlow (j : κ) (hj : j ∉ C.segment) :
      |(C.basis.repr (D.parameter + Q.rhoU) j).re| ≤ ℓ := by
    rcases hremaining j hj with hjlow | ⟨z, hz⟩
    · exact hjlow
    · rw [hz]
      exact hzero z
  exact hno (D.separated_classical_realization C hX hIrred hsegment hh hlh hhigh hlow).2

end ClassicalFPP.SectionFour
