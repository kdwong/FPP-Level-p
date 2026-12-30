import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureToralPlanes
import AlgebraicFPP.OrthogonalPlaneSigns
import AlgebraicFPP.SpinContents
import ClassicalFPP.SectionSevenTransfer
import ClassicalFPP.SectionSevenLineRows

/-! The two signed spin weights on the chosen compact Cartan at zero content. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

local notation "Ix" => Fin a ⊕ Fin b

local notation "T₀" => signatureToralUnit P hθ D hD

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)

theorem signedWeight_toralUnit (v : Ix → ℝ) (i : Ix) :
    realCoordinateWeightMap (e₀) v ((T₀) i) = (v i : ℂ) * (s.units i : ℂ) := by
  have he := congrArg (fun χ : Dual ℂ D.h ↦ χ ((T₀) i))
    ((e₀).sum_repr (realCoordinateWeightMap (e₀) v))
  rw [← he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    realCoordinateWeightMap_coefficients, PlaneSigns.apply, signatureToralUnit_eval,
    Units.smul_def, smul_eq_mul]
  simp [mul_ite]

theorem shiftedRows_toralUnit (x : Fin a → ℤ) (y : Fin b → ℤ) (i : Ix) :
    shiftedRows (e₀) x y ((T₀) i) =
      ((Sum.elim x y i : ℤ) + 1 / 2 : ℂ) * (s.units i : ℂ) := by
  rw [shiftedRows, signedWeight_toralUnit]
  cases i <;> simp

theorem spinRows_toralUnit_square (ha : Antitone α) (hb : Antitone β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hz : ∀ i, SectionSeven.contents α β ε δ i = 0)
    (i : Ix) : (spinRows (e₀) α β) ((T₀) i) * (spinRows (e₀) α β) ((T₀) i) = 1 / 4 := by
  rw [spinRows,shiftedRows_toralUnit]
  cases i with
  | inl i =>
    have hi := ((spin_zero_iff ha hb hδ i).mp (hz (.inl (.inl i)))).1
    cases h : s.top.flip i <;>
      norm_num [PlaneSigns.units,RowSigns.unit,hi,h]
  | inr i =>
    have hi := ((spin_zero_iff hb ha hε i).mp (hz (.inl (.inr i)))).1
    cases h : s.bottom.flip i <;>
      norm_num [PlaneSigns.units,RowSigns.unit,hi,h]

theorem spinRows_left_reversal (α : Weight a) (β : Weight b) (i : Fin a)
    (hi : α i = 0) (j : Ix) :
    shiftedRows (e₀) (SectionFive.minusculeShift α (.inr i)) (fun k ↦ β k) ((T₀) j) =
    if Sum.inl i = j then -(spinRows (e₀) α β) ((T₀) j) else (spinRows (e₀) α β) ((T₀) j) := by
  rw [spinRows,shiftedRows_toralUnit,shiftedRows_toralUnit]
  cases j with
  | inl k =>
    by_cases hk : i = k
    · subst k
      simp [SectionFive.minusculeShift,hi]
      <;> ring
    · simp [SectionFive.minusculeShift,hk,Ne.symm hk]
  | inr k => simp

theorem spinRows_right_reversal (α : Weight a) (β : Weight b) (i : Fin b)
    (hi : β i = 0) (j : Ix) :
    shiftedRows (e₀) (fun k ↦ α k) (SectionFive.minusculeShift β (.inr i)) ((T₀) j) =
    if Sum.inr i = j then -(spinRows (e₀) α β) ((T₀) j) else (spinRows (e₀) α β) ((T₀) j) := by
  rw [spinRows,shiftedRows_toralUnit,shiftedRows_toralUnit]
  cases j with
  | inr k =>
    by_cases hk : i = k
    · subst k
      simp [SectionFive.minusculeShift,hi]
      <;> ring
    · simp [SectionFive.minusculeShift,hk,Ne.symm hk]
  | inl k => simp

end ClassicalFPP.SectionSix
