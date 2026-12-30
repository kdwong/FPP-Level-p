import AlgebraicFPP.Symplectic.UnitaryChangedContext
import AlgebraicFPP.Symplectic.UnitaryChangeInduction
import AlgebraicFPP.Symplectic.TranslatedSeries

/-! A standard unitary parametrization in any realization of the same
matrix group, with its original labels and both induction stages. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)

theorem changed_block {d : UnitaryBlockDatum p q} (hd : C.HasInducedBlockData d) :
    (C.changed D).HasInducedBlockData d := by
  have hx : (C.changed D).InInducedSeries d ((L₀).pull (F.representation d)) :=
    C.change_series (C.changed D) hd
  exact hx.of_iso (Y := (T₀).representation d)
    (PairCharacter.trivialOn_iso ((L₀).pull (F.representation d)))

theorem changed_standard (std : C.IsStandard) : (C.changed D).IsStandard := by
  refine ⟨C.changed_compact D std.1,C.changed_tangent D std.2.1,?_⟩
  intro d hd
  obtain ⟨hl,⟨Λ,hΛ,hc⟩,hs⟩ := std.2.2 d hd
  exact ⟨(F.cover_lowest (L₀) (χ₀) _ _).mpr hl,
    ⟨Λ,hΛ,C.changed_character D hc⟩,C.changed_block D hs⟩

end ClassicalFPP.UnitaryMatrixCoordinates
