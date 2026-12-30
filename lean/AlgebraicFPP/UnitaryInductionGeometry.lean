import AlgebraicFPP.UnitaryInductionContext

/-! The geometric part of the block induction coordinates. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}

/-- Existence of the two algebraic compact subgroups with the
indicated pairs, split basis and block parabolic. -/
def HasInductionCoordinates (C : UnitaryMatrixCoordinates F)
    (d : UnitaryBlockDatum p q) : Prop :=
  ∃ (B D : Type) (hB : CommRing B) (hD : CommRing D)
    (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hDH : @HopfAlgebra ℂ D _ hD.toSemiring),
    letI := hB
    letI := hD
    letI := hBH
    letI := hDH
    Nonempty (C.BlockInductionCoordinates d B D)

theorem HasInductionCoordinates.of_induced {X : Representations.{0} P}
    (h : C.InInducedSeries d X) : C.HasInductionCoordinates d := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,_⟩ := h
  exact ⟨B,D,hB,hD,hBH,hDH,⟨Q⟩⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
