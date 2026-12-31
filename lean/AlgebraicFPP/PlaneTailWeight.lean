import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureSpinTailWeight
import AlgebraicFPP.OrthogonalTailCartan

/-! Restriction of both compact rows to an arbitrary retained orthogonal summand. -/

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
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
variable [ρP : P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "q₁" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁
local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "e₁" => signatureChosenCompactDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁
local notation "b₀" => Basis.ofEquivFun (q₀)
local notation "b₁" => Basis.ofEquivFun (q₁)
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

variable {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ)
  {X : HC.{0} ρP.pair}
local notation "f₀" => s.basis (e₀)
local notation "f₁" => (s.tail hr ht).basis (e₁)

open private equal_coordinates_of_signed from AlgebraicFPP.SignatureSpinTailWeight

theorem retained_tail_weight
    (hs : ∀ i, (f₀) (tailSlots hr ht i) C.compactGrading = 0)
    (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
    (hw : I.weight = spinRows (f₀) α β) (i : Fin r ⊕ Fin t) :
    (I.selectedLevi h23).lowestWeight ((b₀) (tailSlots hr ht i)) =
      spinRows (f₁) (tailWeight α hr) (tailWeight β ht) ((b₁) i) := by
  have h := hs i
  have h' : (s.units (tailSlots hr ht i) : ℂ) *
      ((e₀) (tailSlots hr ht i) C.compactGrading) = 0 :=
    (s.apply (e₀) (tailSlots hr ht i) C.compactGrading).symm.trans h
  have h0 := (mul_eq_zero.mp h').resolve_left (Units.ne_zero _)
  have hs₀ := exterior_shift_coordinate (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD Q C
    (tailSlots hr ht i) ((congrArg Complex.re h0).trans Complex.zero_re)
  have ht₀ := coordinate_of_vanishing (e₀) (I.selectedLevi h23).weight_shift hs₀
  have hwt := congrArg (fun ζ : Dual ℂ D.h ↦ (e₀).repr ζ (tailSlots hr ht i)) hw
  have ht₁ := ht₀.trans hwt
  have hx := spin_rows_repr (f₀) α β (tailSlots hr ht i)
  have hy := spin_rows_repr (f₁) (tailWeight α hr) (tailWeight β ht) i
  have he : Sum.elim α β (tailSlots hr ht i) =
      Sum.elim (tailWeight α hr) (tailWeight β ht) i := by cases i <;> rfl
  rw [he] at hx
  have hu : (s.tail hr ht).units i = s.units (tailSlots hr ht i) := by cases i <;> rfl
  have h₂ := equal_coordinates_of_signed s (s.tail hr ht) (e₀) (e₁) _ _
    (tailSlots hr ht i) i hu (hx.trans hy.symm)
  have hh := ht₁.trans h₂
  simp only [signatureChosenCompactDualBasis,Basis.dualBasis_repr] at hh
  exact hh

#print axioms retained_tail_weight
end ClassicalFPP.SectionSix
