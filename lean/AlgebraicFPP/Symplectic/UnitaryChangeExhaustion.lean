import AlgebraicFPP.Symplectic.UnitaryChangeLowest
import AlgebraicFPP.Symplectic.UnitaryChangedStandard
import AlgebraicFPP.Symplectic.UnitarySeriesExhaustion

/-! Invariance of the prescribed-lowest-type parametrization of
irreducible Hermitian modules with real infinitesimal character. -/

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
local notation "M₀" => D.matrixCover C
open CategoryTheory

theorem reverse_matrix (Y : Representations.{0} Q) :
    C.matrixAction ((M₀).pull Y) = (C.changed D).matrixAction Y := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  change Y.action (D.lie.symm (C.lie (C.lie.symm x))) v = Y.action (D.lie.symm x) v
  rw [C.lie.apply_symm_apply]

theorem changed_exhaustion (h : C.SeriesExhaustion) :
    (C.changed D).SeriesExhaustion := by
  intro Y hc hi hf hr ν hl
  have hreal : C.RealMatrixParameter ((M₀).pull Y) := by
    unfold RealMatrixParameter
    rw [C.reverse_matrix D Y]
    exact hr
  obtain ⟨d,hd,he,hs⟩ := h ((M₀).pull Y) (C.reverse_hc D hc) (C.reverse_simple D hi)
    (C.reverse_form D hf) hreal ν ((C.reverse_lowest D Y ν).mp hl)
  refine ⟨d,hd,he,?_⟩
  have hx : (C.changed D).InInducedSeries d ((L₀).pull ((M₀).pull Y)) :=
    C.change_series (C.changed D) hs
  exact hx.of_iso (C.undo_change D Y).symm

end ClassicalFPP.UnitaryMatrixCoordinates
