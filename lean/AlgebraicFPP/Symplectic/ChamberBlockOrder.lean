import AlgebraicFPP.Symplectic.ChamberCompactPermutations
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct
import ClassicalFPP.SectionFiveQuaternionicComplexPointEquiv
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
import ClassicalFPP.ProductCompactPoints

/-! Simultaneous reordering of inducing lines and their compact points. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r

abbrev positiveChamberPermutation (m : ℕ) (a : QuaternionicOrdinaryChamber s) :
    Equiv.Perm (Fin (s + m)) :=
  let e : Fin s ⊕ Fin m ≃ Fin (s + m) := finSumFinEquiv
  (e.symm.trans (Equiv.sumCongr a.1 (Equiv.refl (Fin m)))).trans e

theorem hPositiveChamberPermutationLine (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
    (positiveChamberPermutation m) a (i.castAdd m) = (a.1 i).castAdd m := by
  simp [positiveChamberPermutation]

theorem hPositiveChamberPermutationResidual (a : QuaternionicOrdinaryChamber s) (i : Fin m) :
    (positiveChamberPermutation m) a (i.natAdd s) = i.natAdd s := by
  simp [positiveChamberPermutation]

abbrev chamberPositiveElement (m : ℕ) (a : QuaternionicOrdinaryChamber s) :=
  endQuaternionPermutation ((positiveChamberPermutation m) a)

theorem hChamberPositiveAssembly (a : QuaternionicOrdinaryChamber s) :
    endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a) =
      symplecticReindex (S := ℂ) finSumFinEquiv
        (symplecticDirectSum (endQuaternionSymplecticHom s (endQuaternionPermutation a.1),
          (1 : Matrix.symplecticGroup (Fin m) ℂ))) := by
  apply Subtype.ext
  change endQuaternionMatrix (s + m) (endQuaternionPermutation ((positiveChamberPermutation m) a)) =
    symplecticCoordinateReindex (S := ℂ) finSumFinEquiv
      ((quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) ℂ).symm
        (Matrix.fromBlocks (endQuaternionMatrix s (endQuaternionPermutation a.1)) 0 0 1))
  have hdisj (i : Fin s) (j : Fin m) : i.castAdd m ≠ j.natAdd s :=
    fun h ↦ Sum.inl_ne_inr ((finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).injective
      (show finSumFinEquiv (Sum.inl i) = finSumFinEquiv (Sum.inr j) from h))
  have hdisj' (j : Fin m) (i : Fin s) : j.natAdd s ≠ i.castAdd m := (hdisj i j).symm
  ext (u | u) (v | v)
  all_goals
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).surjective u
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m)).surjective v
    cases u <;> cases v <;>
      simp [hNativePermutationEntry, symplecticCoordinateReindex,
        quaternionicCompactBlockCoordinatesRing, Matrix.symm_reindexAlgEquiv,
        Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks,
        Matrix.one_apply, Pi.single_apply, positiveChamberPermutation, hdisj, hdisj'] <;> omega

theorem hChamberPositiveProduct (a : QuaternionicOrdinaryChamber s)
    (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a) *
        (quaternionicOrdinaryCompactProductHom s m ℂ q).1 =
      (quaternionicOrdinaryCompactProductHom s m ℂ
        (fun j ↦ q.1 (a.1.symm j), q.2)).1 *
        endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a) := by
  rw [hChamberPositiveAssembly, quaternionicOrdinaryCompactProductHom_left,
    quaternionicOrdinaryCompactProductHom_left]
  let R := (symplecticReindex (S := ℂ) (finSumFinEquiv : Fin s ⊕ Fin m ≃ Fin (s + m))).toMonoidHom
  let D := symplecticDirectSum (I := Fin s) (J := Fin m) (S := ℂ)
  change R (D (endQuaternionSymplecticHom s (endQuaternionPermutation a.1), 1)) *
      R (D (symplecticLineProduct (Fin s) ℂ q.1, q.2)) =
    R (D (symplecticLineProduct (Fin s) ℂ (fun j ↦ q.1 (a.1.symm j)), q.2)) *
      R (D (endQuaternionSymplecticHom s (endQuaternionPermutation a.1), 1))
  rw [← R.map_mul, ← R.map_mul]
  apply congrArg R
  rw [← D.map_mul, ← D.map_mul]
  apply congrArg D
  apply Prod.ext
  · exact hNativePermutationLineProduct a.1 q.1
  · simp

abbrev chamberNegativeElement (a : QuaternionicOrdinaryChamber s) :=
  endQuaternionPermutation a.1

theorem hChamberNegativeProduct (a : QuaternionicOrdinaryChamber s)
    (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    endQuaternionSymplecticHom s (chamberNegativeElement a) *
        (quaternionicOrdinaryCompactProductHom s m ℂ q).2 =
      (quaternionicOrdinaryCompactProductHom s m ℂ
        (fun j ↦ q.1 (a.1.symm j), q.2)).2 *
        endQuaternionSymplecticHom s (chamberNegativeElement a) := by
  rw [quaternionicOrdinaryCompactProductHom_right, quaternionicOrdinaryCompactProductHom_right]
  apply Subtype.ext
  exact hNativePermutationTwistedLineProduct a.1 q.1

abbrev complexMatrixPoint (s m : ℕ) :
    (Matrix.symplecticGroup (Fin (s + m)) ℂ × Matrix.symplecticGroup (Fin s) ℂ) →*
      WithConv ((ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ) :=
  productPointHom R[s + m] R[s]
    (quaternionicCompactSymplecticPointEquiv (s + m)).symm.toMonoidHom
    (quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom

theorem hComplexMatrixPoint (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
    (B : Matrix.symplecticGroup (Fin s) ℂ) :
    (complexMatrixPoint s m) (A, B) =
      WithConv.toConv (quaternionicCompactProductComplexEval (s + m) s A B) := by
  apply (productPointEquiv R[s + m] R[s]).injective
  have hp := productPointHom_equiv R[s + m] R[s]
    (quaternionicCompactSymplecticPointEquiv (s + m)).symm.toMonoidHom
    (quaternionicCompactSymplecticPointEquiv s).symm.toMonoidHom A B
  change productPointEquiv R[s + m] R[s] ((complexMatrixPoint s m) (A, B)) = _ at hp
  rw [hp]
  apply Prod.ext
  · apply WithConv.ext
    change ((quaternionicCompactSymplecticPointEquiv (s + m)).symm A).ofConv =
      (quaternionicCompactProductComplexEval (s + m) s A B).comp
        (productCoordinateInl R[s + m] R[s]).toAlgHom
    rw [quaternionicCompactSymplecticPointEquiv_symm]
    exact (quaternionicCompactProductComplexEval_left (s + m) s A B).symm
  · apply WithConv.ext
    change ((quaternionicCompactSymplecticPointEquiv s).symm B).ofConv =
      (quaternionicCompactProductComplexEval (s + m) s A B).comp
        (productCoordinateInr R[s + m] R[s]).toAlgHom
    rw [quaternionicCompactSymplecticPointEquiv_symm]
    exact (quaternionicCompactProductComplexEval_right (s + m) s A B).symm

end ClassicalFPP.SectionFive.Chamber
