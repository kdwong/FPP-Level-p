import AlgebraicFPP.PositiveCompactMatrixEntry
import AlgebraicFPP.UnitaryPlaneMatrices

/-! On the selected planes, the diagonal formula and the order
of the positive element determine the first-factor highest weights. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {η ν : Dual ℂ D.h}

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b p q : ℕ} (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
  (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)

local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

def planeUnitaryDiagonal (H : D.h) : Fin (p + q) → ℂ :=
  Sum.elim (fun i ↦ e (.inl (l i)) H) (fun j ↦ e (.inr (r j)) H) ∘ finSumFinEquiv.symm

theorem unitaryPlaneMatrices_of_diagonal (f : Q.l →ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hf : ∀ H, f (Q.leviPair.inclusion (C.tangent H)) =
      Matrix.diagonal (planeUnitaryDiagonal e l r H))
    (ht : Antitone (fun i ↦ (e (.inl i) D.positiveElement).re))
    (hb : Antitone (fun j ↦ (e (.inr j) D.positiveElement).re)) :
    UnitaryPlaneMatrices C f e l r := by
  constructor
  · intro H i j
    rw [hf]
    simp [Matrix.diagonal_apply,
      Sum.inl.injEq,planeUnitaryDiagonal,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
  · intro H i j
    rw [hf]
    simp [Matrix.diagonal_apply,
      Sum.inr.injEq,planeUnitaryDiagonal,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
  intro Y hY
  have hm : (Q.leviPair.inclusion Y).val = Q.ambientPair.inclusion Y :=
    DFunLike.congr_fun Q.levi_inclusion Y
  have hp := compact_matrix_entry_zero P₀.k Q.l D.h D.positiveElement
    (Q.leviPair.inclusion (C.tangent D.positiveElement)) (C.tangent_eq _) f _
    (hf D.positiveElement) (Q.leviPair.inclusion Y) (by rw [hm]; exact hY)
  constructor
  · intro i j hij
    apply hp
    simpa only [planeUnitaryDiagonal,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inl] using ht (l.monotone (le_of_not_gt hij))
  intro i j hij
  apply hp
  simpa only [planeUnitaryDiagonal,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inr] using hb (r.monotone (le_of_not_gt hij))

end ClassicalFPP
