import AlgebraicFPP.Symplectic.BlockRadicalTrace
import AlgebraicFPP.Symplectic.OrderedSlotRho
import AlgebraicFPP.Symplectic.BlockSignedList
import AlgebraicFPP.Symplectic.BlockEvaluation
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The sum of the Levi character and the determinant differential.
The decreasing order within each block accounts for the sign of ρ. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "b" => fun i ↦ (r.slot i).1
local notation "σ" => r.slot.trans Q.order.symm


theorem inducing_ordered (X : Q.parabolic) (Y : Q.borel)
    (h : (Q.projection X : g) = Y.val) :
    Q.inducingDifferential Y =
      ∑ i, ((d.leviContent ((b) i) + d.splitExponent (r.slot i) +
        d.splitRho (r.slot i) : ℝ) : ℂ) * Q.orderedLie r X.val i i := by
  unfold inducingDifferential
  rw [← (σ).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : Q.order ((σ) i) = r.slot i := Q.order.apply_symm_apply _
  rw [he,← h]
  change _ * Q.orderedLie r (Q.projection X : g) i i = _
  rw [Q.ordered_projection r X,if_pos rfl]

private theorem rho_ordered (i : I) :
    (d.rhoRadical ((b) i) : ℂ) + (d.splitRho (r.slot i) : ℂ) =
      -matrixStandardRho (p + q) i := by
  have h := congrArg Complex.ofReal (r.rho i)
  simpa only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat,
    matrixStandardRho,neg_div] using h

theorem orderedDifferential (X : Q.parabolic) (Y : Q.borel)
    (h : (Q.projection X : g) = Y.val) :
    Q.inducingDifferential Y + LinearMap.trace ℂ Q.radical (Q.radicalAction X) =
      ∑ i, ((d.splitCoordinate (r.slot i) : ℂ) - matrixStandardRho (p + q) i) *
        Q.orderedLie r X.val i i := by
  rw [Q.inducing_ordered r X Y h,Q.radicalTrace r X,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul,sub_eq_add_neg,← rho_ordered r i]
  unfold UnitaryBlockDatum.leviContent UnitaryBlockDatum.splitCoordinate
  simp only [Complex.ofReal_add,Complex.ofReal_sub]
  ring

variable {V : Representations.{0} Q.ambientPair}

theorem evaluate_lower (E : Q.Evaluation V) (x : M) (hx : ∀ i j, i < j → x i j = 0) (v : V.V) :
    E.map (V.action ((Q.orderedLie r).symm x) v) =
      (∑ i, ((d.splitCoordinate (r.slot i) : ℂ) - matrixStandardRho (p + q) i) *
        x i i) • E.map v := by
  let e := Q.orderedLie r
  have he : Q.orderedLie r (e.symm x) = x := e.apply_symm_apply _
  obtain ⟨hp,hb⟩ := Q.lower_mem r (e.symm x) (by rw [he]; exact hx)
  let X : Q.parabolic := ⟨e.symm x,hp⟩
  let Y : Q.borel := ⟨(Q.projection X : g),hb X rfl⟩
  refine (E.eigen X Y rfl v).trans ?_
  rw [Q.orderedDifferential r X Y rfl,show Q.orderedLie r X.val = x from he]

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
