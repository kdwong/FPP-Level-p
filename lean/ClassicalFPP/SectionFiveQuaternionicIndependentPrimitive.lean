import ClassicalFPP.SectionFiveQuaternionicIndependentConstituent
import ClassicalFPP.SectionFiveMinusculeLongRaising
import ClassicalFPP.FiniteSl2HighestEquivalence

/-! Primitive highest vectors in the actual original independent-factor constituent. -/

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

theorem quaternionicIndependentCompactLieAction_cartan (r : ℕ)
    (η : CompactType (quaternionicCompactCoordinateAlgebra r)) (i : Fin r) :
    quaternionicIndependentCompactLieAction r η (finiteSl2Generator i 2) =
      quaternionicCompactMatrixAction r η.action (minusculeDiagonal (Pi.single i 1)).val := by
  letI := η.action
  change ((lieAction (Fin η.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv r).symm.toLieHom)
    (minusculeIndependentLinesLieHom (DirectSum.of (fun _ : Fin r ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      i (TauCeti.slFinTwoBasis ℂ 2))) = _
  rw [minusculeIndependentLinesLieHom_of, minusculeLineLieHom_basis]
  rfl

/-- Every vector on the original highest-character line is primitive
for each prescribed independent rank-one factor. -/
theorem quaternionicIndependentCompactLieAction_raising_zero
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (β : Fin (n + 1) → ℤ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (β i : ℂ))))
    (u : Fin η.dim → ℂ) (hu : u ∈ quaternionicCompactDiagonalWeightSpace (n + 1) η.action β)
    (i : Fin (n + 1)) :
    quaternionicIndependentCompactLieAction (n + 1) η (finiteSl2Generator i 0) u = 0 := by
  letI := η.action
  let e := (lieAction (Fin η.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) (Fin η.dim → ℂ) :=
    LieRingModule.compLieHom _ e
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) (Fin η.dim → ℂ) :=
    LieModule.compLieHom _ e
  obtain ⟨v, hv⟩ := hη
  rw [originalCompactType_highest_torusSpace_eq_span n η β v hv] at hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have hvE : e (minusculeLongRoot i) v = 0 :=
    minuscule_highest_longRoot_annihilates n _ v hv i
  change e (minusculeIndependentLinesLieHom
    (DirectSum.of (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      i (TauCeti.slFinTwoBasis ℂ 0))) u = 0
  rw [minusculeIndependentLinesLieHom_of, minusculeLineLieHom_basis]
  change e (minusculeLongRoot i) u = 0
  rw [← hc, map_smul, hvE, smul_zero]

/-- The actual original constituent has a nonzero primitive vector
with the prescribed highest weight in every independent factor. -/
theorem originalCompactType_independentLines_primitive_constituent
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (β : Fin (n + 1) → ℤ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (β i : ℂ)))) :
    let d := quaternionicIndependentCompactLieAction (n + 1) η
    letI : LieRingModule (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieModule.compLieHom _ d
    ∃ u : Fin η.dim → ℂ, u ≠ 0 ∧
      (∀ i : Fin (n + 1), ⁅finiteSl2Generator i 2, u⁆ = (β i : ℂ) • u) ∧
      (∀ i : Fin (n + 1), ⁅finiteSl2Generator i 0, u⁆ = 0) ∧
      LieModule.IsIrreducible ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (LieSubmodule.lieSpan ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) {u}) := by
  let d := quaternionicIndependentCompactLieAction (n + 1) η
  letI : LieRingModule (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (Fin η.dim → ℂ) := LieModule.compLieHom _ d
  obtain ⟨u, hu0, hu, hirr⟩ := originalCompactType_independentLines_constituent n η β hη
  refine ⟨u, hu0, ?_, ?_, hirr⟩
  · intro i
    change d (finiteSl2Generator i 2) u = _
    rw [quaternionicIndependentCompactLieAction_cartan]
    exact (mem_quaternionicCompactDiagonalWeightSpace (n + 1) η.action β u).mp hu i
  · exact fun i ↦ quaternionicIndependentCompactLieAction_raising_zero n η β hη u hu i

end ClassicalFPP.SectionFive
