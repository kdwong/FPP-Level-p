import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourTrivialSign

/-! Evaluation of the deformation on the enlarged standard module. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis n (Fin m) J I e d
local notation "P" => originalSymplecticCartanPair n
local notation "N" => lemma47SplitNormalizedData (n := n) w
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
/-- The deformation adds the same parameter to each prescribed trivial
line and fixes the other determinant parameters. -/
def plateauTrivialLineParameters (S : Finset (Fin b)) (t : J → ℂ) (v : ℂ) : J → ℂ :=
  fun i ↦ t i + match i with
    | .inr (.inr a) => if a ∈ S then v else 0
    | _ => 0

include e d hd he in
private theorem plateauTrivialLine_trace (a : Fin b) (X : lemma47OriginalSplitParabolicLie n w) :
    lemma47SplitFibreTrace (n := n) w (d (.inr (.inr a))) ((lemma47OriginalSplitLeviProjection n w) X) =
      (symplecticComplexification X.val).val (.inl (plateauTrivialLineAxis e a))
        (.inl (plateauTrivialLineAxis e a)) := by
  let A : I (.inr (.inr a)) ≃ lemma47SplitFibre w (d (.inr (.inr a))) :=
    lemma47PositiveSplitFibreEquiv I e d hd he (.inr (.inr a))
  have hmat (i : Fin n ⊕ Fin n) :
      (symplecticComplexification ((lemma47OriginalSplitLeviProjection n w) X).val).val i i =
        (symplecticComplexification X.val).val i i := by
    let Y : lemma47SplitParabolicMatrixLie (S := ℂ) w := ⟨symplecticComplexification X.val, X.property⟩
    change (symplecticComplexification
      (symplecticComplexification.symm ((lemma47SplitLeviProjection w) Y).val)).val i i = _
    rw [LieEquiv.apply_symm_apply]
    change (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i then Y.val.val i i else 0) = _
    exact if_pos rfl
  change (∑ i : lemma47SplitFibre w (d (.inr (.inr a))),
    (symplecticComplexification ((lemma47OriginalSplitLeviProjection n w) X).val).val i.val i.val) = _
  rw [← A.sum_comp]
  change (∑ i : Fin 1, (symplecticComplexification
    ((lemma47OriginalSplitLeviProjection n w) X).val).val
      (.inl (e (.inr ⟨.inr (.inr a), i⟩))) (.inl (e (.inr ⟨.inr (.inr a), i⟩)))) = _
  rw [Fin.sum_univ_one, hmat]
  rfl

include e d hd he in
/-- On the enlarged parabolic, the varying character has differential
given by the sum of the split diagonal entries on the moving lines. -/
theorem plateauTrivialLine_differential (S : Finset (Fin b)) (t : J → ℂ) (v : ℂ)
    (X : lemma47OriginalSplitParabolicLie n w) :
    (lemma47SplitDeterminantParameters (n := n) w d (plateauTrivialLineParameters S t v)).differential X -
      (lemma47SplitDeterminantParameters (n := n) w d t).differential X =
      v * zeroMovingLineEvaluation (S.map (plateauTrivialLineAxis e)) X.val := by
  rw [lemma47SplitDeterminantParameters_differential, lemma47SplitDeterminantParameters_differential,
    ← Finset.sum_sub_distrib]
  simp only [plateauTrivialLineParameters, Fintype.sum_sum_type, add_mul, add_sub_cancel_left,
    zero_mul, Finset.sum_const_zero, zero_add]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ S) = S by ext i; simp]
  rw [← Finset.mul_sum]
  congr 1
  change _ = ∑ i ∈ S.map (plateauTrivialLineAxis e), (symplecticComplexification X.val).val (.inl i) (.inl i)
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  exact plateauTrivialLine_trace e d hd he a X

end ClassicalFPP.SectionFour
