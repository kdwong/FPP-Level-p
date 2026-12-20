import ClassicalFPP.SectionFourTrivialDescendingWallSequence
import ClassicalFPP.SectionFourLemma47StandardModule

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The differential of the determinant of a split fibre is the trace
on its signed axes. This formula holds for negative and zero fibre
labels as well. -/
theorem lemma47SplitProjectedFibreTrace_eq_sum (y : Fin n → ℝ)
    (a : ℝ) (X : lemma47OriginalSplitParabolicLie n y) :
    lemma47SplitFibreTrace y a (lemma47OriginalSplitLeviProjection n y X) =
      ∑ i : lemma47SplitFibre y a, (symplecticComplexification X.val).val i.val i.val := by
  change (∑ i : lemma47SplitFibre y a,
    (symplecticComplexification ((lemma47OriginalSplitLeviProjection n y) X).val).val i.val i.val) = _
  simp only [lemma47OriginalSplitLeviProjection_entry, if_true]

/-- For two associated flags the differential on a given original
determinant factor is identical on their common Lie algebra elements.
The signed fibre is tracked by an axis belonging to it. -/
theorem lemma47SplitDeterminantParameters_eq_of_same_partition
    {J : Type} [Fintype J] (x y : Fin n → ℝ)
    (hpart : ∀ i j : Ax, w y i = w y j ↔ w x i = w x j)
    (a : J → Ax) (t : J → ℂ)
    (X : lemma47OriginalSplitParabolicLie n x) (Y : lemma47OriginalSplitParabolicLie n y)
    (hXY : X.val = Y.val) :
    (lemma47SplitDeterminantParameters y (fun j ↦ w y (a j)) t).differential Y =
      (lemma47SplitDeterminantParameters x (fun j ↦ w x (a j)) t).differential X := by
  classical
  rw [lemma47SplitDeterminantParameters_differential,
    lemma47SplitDeterminantParameters_differential]
  apply Finset.sum_congr rfl
  intro j _
  simp only [lemma47SplitProjectedFibreTrace_eq_sum]
  congr 1
  change (∑ i : {i : Ax // w y i = w y (a j)}, (symplecticComplexification Y.val).val i.val i.val) =
    ∑ i : {i : Ax // w x i = w x (a j)}, (symplecticComplexification X.val).val i.val i.val
  rw [← hXY]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun i ↦ hpart i (a j))) _ _
    (fun _ ↦ rfl)

section PrescribedParameters

variable {m R l b : ℕ}

private def firstAxis (j : Lemma47SplitBlock R l b) : lemma47SplitBlockAxes j :=
  match j with
  | .inl _ => 0
  | .inr _ => 0

private def associatedAxis (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (j : Lemma47SplitBlock R l b) : Fin n ⊕ Fin n :=
  Sum.inl (e (Sum.inr ⟨j, @firstAxis R l b j⟩))

theorem prescribedSignedAxis_original_grade
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (g : Lemma47SplitBlock R l b → ℝ) (j : Lemma47SplitBlock R l b) :
    w (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e g) (associatedAxis e j) = g j := by
  change lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e g (e (.inr ⟨j, firstAxis j⟩)) = g j
  simp [lemma47SplitAxis]

def lemma47AssociatedDeterminantGrades
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (y : Fin n → ℝ) (j : Lemma47SplitBlock R l b) : ℝ :=
  w y (associatedAxis e j)

/-- The same inducing determinant parameters, expressed on any associated
fine flag in the original signed coordinates. -/
def lemma47AssociatedDeterminantParameters
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (y : Fin n → ℝ) (t : Lemma47SplitBlock R l b → ℂ) :
    PairCharacter (lemma47SplitParabolicPair y) :=
  lemma47SplitDeterminantParameters y (lemma47AssociatedDeterminantGrades e y) t

theorem lemma47AssociatedDeterminantParameters_differential
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (g : Lemma47SplitBlock R l b → ℝ)
    (y : Fin n → ℝ) (t : Lemma47SplitBlock R l b → ℂ) (Y : lemma47OriginalSplitParabolicLie n y)
    (hpart : let x := lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e g
      ∀ i j : Ax, w y i = w y j ↔ w x i = w x j) :
    (lemma47AssociatedDeterminantParameters e y t).differential Y =
      ∑ j, t j * ∑ i : lemma47SplitFibre (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e g) (g j),
        (symplecticComplexification Y.val).val i.val i.val := by
  classical
  let x := lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e g
  unfold lemma47AssociatedDeterminantParameters lemma47AssociatedDeterminantGrades
  rw [lemma47SplitDeterminantParameters_differential]
  apply Finset.sum_congr rfl
  intro j _
  rw [lemma47SplitProjectedFibreTrace_eq_sum]
  congr 1
  change (∑ i : {i : Ax // w y i = w y (associatedAxis e j)},
    (symplecticComplexification Y.val).val i.val i.val) =
    ∑ i : {i : Ax // w x i = g j}, (symplecticComplexification Y.val).val i.val i.val
  rw [← prescribedSignedAxis_original_grade e g j]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight (fun i ↦ hpart i (associatedAxis e j))) _ _ (fun _ ↦ rfl)

end PrescribedParameters

end ClassicalFPP.SectionFour
