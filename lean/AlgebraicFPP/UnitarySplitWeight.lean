import AlgebraicFPP.UnitarySplitBorel
import AlgebraicFPP.Symplectic.BlockEvaluation
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! Computation of the translated inducing weight in reversed order. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open PolarRestriction
variable (k : Fin d.length)
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p + q)
local notation "M" => UnitaryMatrixLie p q
local notation "N" => Matrix (Fin (m)) (Fin (m)) ℂ

variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)

/-- The normalized parameter of a single summand. -/
def principalRow (d : UnitaryBlockDatum p q) (k : Fin d.length) (u : ℝ)
    (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) : ℂ :=
  (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ)

theorem reverse_rho (i : Fin (m)) :
    (d.splitRho ⟨k,i.rev⟩ : ℂ) = -matrixStandardRho (m) i := by
  have he : i.rev.val + 1 + i.val = (m) := by rw [Fin.val_rev]; omega
  have he' : (i.rev.val : ℂ) + 1 + (i.val : ℂ) = ((m) : ℕ) := by exact_mod_cast he
  change ((((((m) : ℕ) : ℝ) - 1 - 2 * (i.rev.val : ℝ)) / 2 : ℝ) : ℂ) = _
  push_cast
  unfold matrixStandardRho
  push_cast at he' ⊢
  linear_combination -he'

/-- The half-sum correction on the split Borel changes sign in
the reversed order. The trace translation is made on every axis. -/
theorem splitInclusion_weight (u : ℝ) (X : N) (b : Q.borel)
    (he : (Q.splitInclusion k σ hs X).val = b.val) :
    Q.inducingDifferential b - (u : ℂ) * (C.lie (Q.splitInclusion k σ hs X).val).trace =
      ∑ i : Fin (m), (principalRow d k u i.rev - matrixStandardRho (m) i) * X i i := by
  let c (a : d.SplitSlot) : ℂ :=
    ((d.leviContent a.1 + d.splitExponent a + d.splitRho a : ℝ) : ℂ)
  have h : Q.inducingDifferential b = ∑ i : Fin (m), c ⟨k,i.rev⟩ * X i i := by
    change ∑ j, c (Q.order j) * Q.splitCoordinates b.val j j = _
    rw [← he,Q.splitInclusion_matrix]
    refine (Fibre.extend_sum (Q.splitAxes k) X (fun j ↦ c (Q.order j))).trans ?_
    exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun a ↦ c a * X i i) (Q.order_axis k i))
  rw [h,Q.splitInclusion_trace,Matrix.trace,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [c,Complex.ofReal_add,reverse_rho,principalRow,Matrix.diag_apply]
  ring

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
