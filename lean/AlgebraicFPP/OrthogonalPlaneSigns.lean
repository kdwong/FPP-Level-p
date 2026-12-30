import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalRowSigns
import ClassicalFPP.SectionSevenPairEstimate
import ClassicalFPP.SectionSixFactorTransfer

/-! Reorienting the compact planes of the two rows preserves the
noncompact weights and the positive compact coroots. -/

noncomputable section
open Module LieAlgebra ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

structure PlaneSigns (a b ε δ : ℕ) where
  top : RowSigns a ε
  bottom : RowSigns b δ

namespace PlaneSigns

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ) {H : Type} [AddCommGroup H] [Module ℂ H]
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H))

def units : (Fin a ⊕ Fin b) → ℂˣ := Sum.elim s.top.unit s.bottom.unit

def basis : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H) := e.unitsSMul s.units

def along (ε δ : ℕ) (χ : Dual ℂ H) : PlaneSigns a b ε δ :=
  ⟨RowSigns.along ε (fun i ↦ e.repr χ (.inl i)), RowSigns.along δ (fun j ↦ e.repr χ (.inr j))⟩

theorem apply (i : Fin a ⊕ Fin b) (Y : H) : s.basis e i Y = s.units i • e i Y := by
  rw [basis, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, LinearMap.smul_apply]

theorem repr (χ : Dual ℂ H) (i : Fin a ⊕ Fin b) :
    (s.basis e).repr χ i = (s.units i)⁻¹ • e.repr χ i := Basis.repr_unitsSMul _ _ _ _

theorem coroot (Y : H) (h : RowCoroot e Sum.inl ε Y ∨ RowCoroot e Sum.inr δ Y) :
    RowCoroot (s.basis e) Sum.inl ε Y ∨ RowCoroot (s.basis e) Sum.inr δ Y :=
  h.imp (s.top.positive_coroot e Sum.inl s.units (fun _ ↦ rfl) Y)
    (s.bottom.positive_coroot e Sum.inr s.units (fun _ ↦ rfl) Y)

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "col" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

def axes : Idx → Idx := Sum.map s.top.axis s.bottom.axis

theorem axes_involutive : Function.Involutive s.axes := by
  rintro (i|i)
  · exact congrArg Sum.inl (s.top.involutive i)
  exact congrArg Sum.inr (s.bottom.involutive i)

theorem color (i : Idx) : col (s.axes i) = col i := by cases i <;> rfl

theorem diagonal (Y : H) (i : Idx) :
    signatureCartanDiagonalCoordinate (fun k ↦ e k Y) (s.axes i) =
      signatureCartanDiagonalCoordinate (fun k ↦ s.basis e k Y) i := by
  simp only [apply]
  cases i with
  | inl i => exact s.top.weight (fun j ↦ e (.inl j) Y) i
  | inr i => exact s.bottom.weight (fun j ↦ e (.inr j) Y) i

theorem diagonal_reverse (Y : H) (i : Idx) :
    signatureCartanDiagonalCoordinate (fun k ↦ s.basis e k Y) (s.axes i) =
      signatureCartanDiagonalCoordinate (fun k ↦ e k Y) i := by
  rw [← s.diagonal, s.axes_involutive i]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  {f : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}

theorem signed_eq (w : Fin a → ℤ) (z : Fin b → ℤ) :
    signedRows (s.basis f) w z =
    signedRows f (fun i ↦ if s.top.flip i then -w i else w i)
      (fun j ↦ if s.bottom.flip j then -z j else z j) := by
  apply (s.basis f).repr.injective
  ext i
  rw [signedRows, realCoordinateWeightMap_coefficients, s.repr, signedRows,
    realCoordinateWeightMap_coefficients]
  cases i with
  | inl i =>
    simp only [units, Sum.elim_inl, RowSigns.inverse_apply]
    split <;> simp
  | inr i =>
    simp only [units, Sum.elim_inr, RowSigns.inverse_apply]
    split <;> simp

theorem real [IsKilling ℂ (ℂ ⊗[ℝ] g)] (h : RealRows f) : RealRows (s.basis f) := by
  intro B _ _ Q _ C w z
  rw [s.signed_eq]
  exact h C _ _

end PlaneSigns
end ClassicalFPP.SectionSix
