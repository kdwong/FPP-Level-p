import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryInducedLowest
import AlgebraicFPP.UnitaryInductionGeometry
import AlgebraicFPP.Symplectic.LowestStandardSeries

/-! Realization, with the correct infinitesimal character, by selecting from genuine block inductions. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
open Langlands.HarishChandra Representations

theorem HasInductionCoordinates.exists_lowest (h : C.HasInductionCoordinates d)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid) :
    ∃ X : Representations.{0} P, X.IsHarishChandra ∧ X.IsIrreducible ∧
      C.InInducedSeries d X ∧ F.IsLowestOnModule X d.lowestWeight := by
  obtain ⟨B,D,hB,hD,hBH,hDH,⟨Q⟩⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨X,hx,hX,hl,_⟩ := exists_lowest_constituent Q hc hd
  exact ⟨ABPTV.inCoordinates R X,ABPTV.inCoordinates_hc R X,
    (ABPTV.inCoordinates_simple R X).mp hx,hX,hl⟩

/-- The standard family can be realized in the original matrix
coordinates. The choice of constituent is made only for valid data. -/
theorem standard_of_induction_coordinates (hc : C.HasStandardCompactTypes)
    (ht : C.HasStandardTangentRepresentations)
    (h : ∀ d : UnitaryBlockDatum p q, d.IsValid → C.HasInductionCoordinates d) :
    ∃ (G : UnitarySignatureContext P p q) (D : UnitaryMatrixCoordinates G),
      D.compact = C.compact ∧ D.lie = C.lie ∧ G.conjugation = F.conjugation ∧ D.IsStandard := by
  have hx (d : UnitaryBlockDatum p q) : ∃ X : Representations.{0} P, d.IsValid →
      X.IsHarishChandra ∧ X.IsIrreducible ∧ C.InInducedSeries d X ∧
        F.IsLowestOnModule X d.lowestWeight := by
    by_cases hd : d.IsValid
    · obtain ⟨X,hX⟩ := (h d hd).exists_lowest hc hd
      exact ⟨X,fun _ ↦ hX⟩
    exact ⟨F.representation d,fun hv ↦ (hd hv).elim⟩
  choose X hX using hx
  let G : UnitarySignatureContext P p q :=
    { F with
      representation := X
      harishChandra := fun d hd ↦ (hX d hd).1
      irreducible := fun d hd ↦ (hX d hd).2.1 }
  let D := C.onContext G rfl
  refine ⟨G,D,rfl,rfl,rfl,hc,ht,D.realizes_of_lowest_series ?_⟩
  intro d hd
  obtain ⟨_,_,hs,hl⟩ := hX d hd
  have hi : D.InInducedSeries d (X d) :=
    InInducedSeries.onContext (F := F) (C := C) (d := d) (X := X d) G rfl hs
  exact ⟨hl,hi⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
