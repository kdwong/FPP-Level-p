import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreLie
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreBasis
import ClassicalFPP.SymplecticDiagonalEntries

/-! The logarithmic line determinant vanishes on the actual compact inducing tangent. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "E₀" => quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "J" => quaternionicResidualRegularFibreMatrixCoordinates s m i
local notation "p" => Sum.inl (Sum.inl (i.castAdd m))
local notation "n" => Sum.inl (Sum.inr i)
local notation "p'" => Sum.inr (Sum.inl (i.castAdd m))
local notation "n'" => Sum.inr (Sum.inr i)

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

/-- The two diagonal coefficients of the defining line action in the
original quaternionic coordinates. -/
theorem quaternionicResidualRegularFibreTrace_entries (X : L) :
    let C : Matrix Idx Idx ℂ := ((E₀) X.val).val
    quaternionicResidualRegularFibreTrace s m i X =
      (C p p + C p n) + (C p' p' - C p' n') := by
  intro C
  have tr₂ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (F : W ≃ₗ[ℂ] (ℂ × ℂ)) (A : Module.End ℂ W) :
      LinearMap.trace ℂ W A =
        (F (A (F.symm (1, 0)))).1 + (F (A (F.symm (0, 1)))).2 := by
    let K := F.trans (LinearEquiv.finTwoArrow ℂ ℂ).symm
    let T := K.conj A
    have he : T = (LinearMap.toMatrixAlgEquiv' T).toLin' :=
      (Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' T).symm
    rw [← LinearMap.trace_conj' A K]
    change LinearMap.trace ℂ (Fin 2 → ℂ) T = _
    rw [he, Matrix.trace_toLin'_eq]
    simp only [Matrix.trace, Fin.sum_univ_two]
    rfl
  have upper (A : Matrix Idx Idx ℂ) :
      A.mulVec (quaternionicResidualSplitVector s m i (1, 0)) p = A p p + A p n := by
    simp [quaternionicResidualSplitVector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Pi.single_apply, mul_ite]
  have lower (A : Matrix Idx Idx ℂ) :
      A.mulVec (quaternionicResidualSplitVector s m i (0, 1)) p' = A p' p' - A p' n' := by
    simp [quaternionicResidualSplitVector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      sub_eq_add_neg, Pi.single_apply, mul_ite]
  have ha (v : (U).V) : ((U).action X v).val = C.mulVec v.val := rfl
  let u := (E).symm (1, 0)
  let v := (E).symm (0, 1)
  have hu : u.val = quaternionicResidualSplitVector s m i (1, 0) :=
    quaternionicResidualOrdinaryFibreCoordinates_symm_val s m d i
      (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
      (quaternionicResidualRegularParameters_square_injective s) (1, 0)
  have hv : v.val = quaternionicResidualSplitVector s m i (0, 1) :=
    quaternionicResidualOrdinaryFibreCoordinates_symm_val s m d i
      (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
      (quaternionicResidualRegularParameters_square_injective s) (0, 1)
  have hu' : ((E) ((U).action X u)).1 = (((U).action X u).val) p :=
    congrArg Prod.fst (quaternionicResidualOrdinaryFibreCoordinates_apply s m d i
      (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
      (quaternionicResidualRegularParameters_square_injective s) ((U).action X u))
  have hv' : ((E) ((U).action X v)).2 = (((U).action X v).val) p' :=
    congrArg Prod.snd (quaternionicResidualOrdinaryFibreCoordinates_apply s m d i
      (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
      (quaternionicResidualRegularParameters_square_injective s) ((U).action X v))
  have h₁ : ((E) ((U).action X u)).1 = C p p + C p n :=
    hu'.trans ((congrArg (fun w : Idx → ℂ ↦ w p) (ha u)).trans
      ((congrArg (fun w : Idx → ℂ ↦ C.mulVec w p) hu).trans (upper C)))
  have h₂ : ((E) ((U).action X v)).2 = C p' p' - C p' n' :=
    hv'.trans ((congrArg (fun w : Idx → ℂ ↦ w p') (ha v)).trans
      ((congrArg (fun w : Idx → ℂ ↦ C.mulVec w p') hv).trans (lower C)))
  letI : FiniteDimensional ℂ (U).V := FiniteDimensional.of_injective (E).toLinearMap (E).injective
  exact (tr₂ (U).V E ((U).action X)).trans (congrArg₂ (· + ·) h₁ h₂)

/-- The logarithmic determinant of each actual quaternionic line is
zero at every tangent vector of the full compact inducing group. -/
theorem quaternionicResidualRegularFibreTrace_compact_zero
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    quaternionicResidualRegularFibreTrace s m i ((M).inclusion D) = 0 := by
  let H : G := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
  let r := (quaternionicLieCentralizerRestriction (s + m) s H).hom
  let D₀ := coordinateTangentMap r D
  let Z := quaternionicCompactProductDefiningLieEquiv (s + m) s D₀
  let A := Z.1
  let C := ((E₀) (((M).inclusion D : L) : G)).val
  have hi : (((M).inclusion D : L) : G) =
      quaternionicCompactOriginalTangentInclusion (s + m) s D₀ :=
    DFunLike.congr_fun (quaternionicResidualOrdinaryLeviPair_inclusion s m d) D
  have hC : C = (quaternionicCompactBlockCoordinates (Fin (s + m)) (Fin s)).symm
      (Matrix.fromBlocks A.val 0 0 Z.2.val) :=
    (congrArg (fun X : G ↦ ((E₀) X).val) hi).trans
      (quaternionicCompactOriginalTangentInclusion_matrix (s + m) s D₀)
  rw [quaternionicResidualRegularFibreTrace_entries]
  change (C p p + C p n) + (C p' p' - C p' n') = 0
  rw [hC]
  change (A.val (.inl (i.castAdd m)) (.inl (i.castAdd m)) + 0) +
    (A.val (.inr (i.castAdd m)) (.inr (i.castAdd m)) - 0) = 0
  simpa only [add_zero, sub_zero] using symplectic_diagonal_pair A (i.castAdd m)

end ClassicalFPP.SectionFive
