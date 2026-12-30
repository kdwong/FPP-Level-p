import AlgebraicFPP.RealCompactQuotient
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.Symplectic.Restriction
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.AdjointPairAction

/-! The rational compact subgroup of the original split flag parabolic. -/

noncomputable section

open Matrix LieAlgebra CategoryTheory Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
  Langlands.RealCoveringGroups TauCeti.GeneralLinear
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (d : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "H" => coordinateHopfAlgebra ℝ (n + n)
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K
local notation "Psp" => originalSymplecticCartanPair n
local notation "Idx" => Fin n ⊕ Fin n

/-- The real split element in the defining symplectic representation. -/
def lemma47OriginalSplitElement : LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  ⟨Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d), by
    have he : Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d) =
        Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) := by
      ext (i | i) (j | j) <;>
        simp [OrdinaryInduction.splitDiagonalWeights, Matrix.diagonal_apply]
    rw [he]
    exact (fromBlocks_mem_symplecticLie_iff _ _ _ _).mpr
      ⟨by rw [Matrix.diagonal_transpose], Matrix.transpose_zero, Matrix.transpose_zero⟩⟩

/-- The complexified split element in the original defining matrix
coordinates. -/
theorem lemma47ComplexSplitElement_matrix :
    (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)).val =
      Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)) := by
  rw [symplecticComplexification_tmul, one_smul]
  change (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d)).map
    (algebraMap ℝ ℂ) = _
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

/-- The split element in the original full defining matrix coordinates. -/
def lemma47SplitForm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (toSymplecticBlocks n ℝ).symm (lemma47OriginalSplitElement d).val

/-- The defining Hopf ideal of the compact split stabilizer. -/
def lemma47SplitCompactHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  compactSymplecticHopfIdeal n ⊔ bilinearStabilizerHopfIdeal (lemma47SplitForm d)

/-- The coordinate algebra of the full compact split stabilizer. -/
abbrev lemma47SplitCompactCoordinate : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H (lemma47SplitCompactHopfIdeal d)

local notation "O" => lemma47SplitCompactCoordinate d
local notation "B" => ℂ ⊗[ℝ] O

/-- Restriction of the original rational compact group to the split
stabilizer. -/
def lemma47SplitCompactRestriction : K ⟶ O :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_left : compactSymplecticHopfIdeal n ≤ lemma47SplitCompactHopfIdeal d)

private def fromSplitForm : bilinearStabilizerCoordinateHopfAlgebra (lemma47SplitForm d) ⟶ O :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_right : bilinearStabilizerHopfIdeal (lemma47SplitForm d) ≤ lemma47SplitCompactHopfIdeal d)

theorem lemma47SplitCompactRestriction_surjective :
    Function.Surjective (lemma47SplitCompactRestriction d).hom := by
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H (lemma47SplitCompactHopfIdeal d) x
  exact ⟨(compactSymplecticQuotient n).hom y,
    CommHopfAlgCat.quotientMapOfLe_mk H
      (le_sup_left : compactSymplecticHopfIdeal n ≤ lemma47SplitCompactHopfIdeal d) y⟩

/-- The complexified compact restriction for Harish--Chandra modules. -/
def lemma47SplitCompactComplexRestriction : A →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (lemma47SplitCompactRestriction d).hom

private theorem genericFullMatrix_preserves_splitForm :
    let X := (compactSymplecticGenericFullMatrix n).map
      (lemma47SplitCompactRestriction d).hom.toAlgHom
    X * (lemma47SplitForm d).map (algebraMap ℝ O) * X.transpose = (lemma47SplitForm d).map (algebraMap ℝ O) := by
  let Q := bilinearStabilizerCoordinateHopfAlgebra (lemma47SplitForm d)
  let f := (fromSplitForm d).hom.toAlgHom
  have hm : (bilinearStabilizerGenericMatrix (lemma47SplitForm d)).map f =
      (compactSymplecticGenericFullMatrix n).map (lemma47SplitCompactRestriction d).hom.toAlgHom := by
    ext i j
    change (fromSplitForm d).hom
        ((CommHopfAlgCat.mkQuotient H (bilinearStabilizerHopfIdeal (lemma47SplitForm d))).hom
          (genericMatrix ℝ (n + n) i j)) =
      (lemma47SplitCompactRestriction d).hom
        ((compactSymplecticQuotient n).hom (genericMatrix ℝ (n + n) i j))
    exact (CommHopfAlgCat.quotientMapOfLe_mk H
      (le_sup_right : bilinearStabilizerHopfIdeal (lemma47SplitForm d) ≤
        lemma47SplitCompactHopfIdeal d) (genericMatrix ℝ (n + n) i j)).trans
      (CommHopfAlgCat.quotientMapOfLe_mk H
        (le_sup_left : compactSymplecticHopfIdeal n ≤ lemma47SplitCompactHopfIdeal d)
        (genericMatrix ℝ (n + n) i j)).symm
  have hD : ((lemma47SplitForm d).map (algebraMap ℝ Q)).map f =
      (lemma47SplitForm d).map (algebraMap ℝ O) := by
    ext i j
    exact f.commutes _
  have h := congrArg (fun X : Matrix (Fin (n + n)) (Fin (n + n)) Q ↦ X.map f)
    (bilinearStabilizerGenericMatrix_preserves (lemma47SplitForm d))
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hm, hD] at h
  exact h

/-- The universal defining matrix of the compact stabilizer commutes
with the split element over the whole coordinate algebra. -/
theorem lemma47SplitCompactGeneric_commutes :
    Commute ((compactSymplecticGenericMatrix n).map
      (lemma47SplitCompactRestriction d).hom.toAlgHom)
      ((lemma47OriginalSplitElement d).val.map (algebraMap ℝ O)) := by
  let E := toSymplecticBlocks n O
  let f := (lemma47SplitCompactRestriction d).hom.toAlgHom
  have hform : E ((lemma47SplitForm d).map (algebraMap ℝ O)) =
      (lemma47OriginalSplitElement d).val.map (algebraMap ℝ O) := by
    rw [lemma47SplitForm, ← toSymplecticBlocks_map, AlgEquiv.apply_symm_apply]
  have ht (X : Matrix (Fin (n + n)) (Fin (n + n)) O) : E X.transpose = (E X).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  have he : E ((compactSymplecticGenericFullMatrix n).map f) =
      (compactSymplecticGenericMatrix n).map f := (toSymplecticBlocks_map _ _ _).symm
  have hO : ((compactSymplecticGenericMatrix n).map f).transpose *
      (compactSymplecticGenericMatrix n).map f = 1 := by
    have h := congrArg (fun X : Matrix Idx Idx K ↦ X.map f)
      (compactSymplecticGenericMatrix_orthogonal n)
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero f) (map_one f)]
      using h
  apply (orthogonal_preserves_form_iff_commute _ _ hO).mp
  have h := congrArg E (genericFullMatrix_preserves_splitForm d)
  rw [map_mul, map_mul, ht, hform, he] at h
  exact h

/-- The original complexified symplectic Lie algebra equipped with the
rational compact group of the split parabolic. -/
abbrev lemma47SplitAmbientPair :=
  coordinateRestrictedPair (Psp).pairCoordinates (lemma47SplitCompactComplexRestriction d)

def lemma47SplitCompactPairRestriction :
    GKCoordinates.CompactRestriction (Psp).pairCoordinates (lemma47SplitAmbientPair d) :=
  coordinatePairRestriction (Psp).pairCoordinates (lemma47SplitCompactComplexRestriction d)

/-- The full compact group of the split parabolic fixes the split
element under the original rational adjoint coaction. -/
theorem lemma47SplitAmbientPair_adjoint_fixes_split :
    (lemma47SplitAmbientPair d).adjoint.coact
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d) =
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d) ⊗ₜ[ℂ] (1 : B) := by
  change TensorProduct.map LinearMap.id
      (lemma47SplitCompactComplexRestriction d).toAlgHom.toLinearMap
      ((compactOriginalAdjoint n).coact ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)) = _
  apply (originalAdjoint_specialize_fixed_iff n (lemma47SplitCompactComplexRestriction d).toAlgHom
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)).mpr
  rw [symplecticComplexification_tmul, one_smul]
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have h := congrArg (fun X : Matrix Idx Idx O ↦ X.map f)
    (lemma47SplitCompactGeneric_commutes d).eq
  have hD : ((lemma47OriginalSplitElement d).val.map (algebraMap ℝ O)).map f =
      (symplecticRealInclusion (lemma47OriginalSplitElement d)).val.map (algebraMap ℂ B) := by
    ext i j
    change f (algebraMap ℝ O ((lemma47OriginalSplitElement d).val i j)) =
      algebraMap ℂ B (algebraMap ℝ ℂ ((lemma47OriginalSplitElement d).val i j))
    rw [f.commutes, ← IsScalarTower.algebraMap_apply]
  have hX : ((compactSymplecticGenericMatrix n).map
      (lemma47SplitCompactRestriction d).hom.toAlgHom).map f =
      (compactComplexDefiningMatrix n).map (lemma47SplitCompactComplexRestriction d).toAlgHom := by
    ext i j
    rfl
  rw [Matrix.map_mul, Matrix.map_mul, hX, hD] at h
  exact h

/-- Differentiating split invariance places the compact tangent in the
original Levi Lie algebra. -/
theorem lemma47SplitAmbientPair_inclusion_mem_levi (D : AlgebraicGroupLieAlgebra ℂ B) :
    (lemma47SplitAmbientPair d).inclusion D ∈ lemma47OriginalSplitLeviLie n d := by
  let X := (1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d
  let Q := lemma47SplitAmbientPair d
  let Y := Q.inclusion D
  have he := (ABPTV.compactRestriction_differential (P := Psp)
    (lemma47SplitCompactPairRestriction d) D X).symm
  change ⁅Y, X⁆ = LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact X) at he
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  rw [show Q.adjoint.coact X = X ⊗ₜ[ℂ] (1 : B) from
    lemma47SplitAmbientPair_adjoint_fixes_split d] at he
  change ⁅Y, X⁆ = tangentFunctional B D 1 • X at he
  rw [h1, zero_smul] at he
  change symplecticComplexification Y ∈ lemma47SplitLeviMatrixLie (S := ℂ) d
  apply (lemma47SplitLeviMatrixLie_iff_commute d _).mpr
  have hf := congrArg (fun y ↦ (symplecticComplexification y).val) he
  rw [LieEquiv.map_lie, map_zero] at hf
  change (symplecticComplexification Y).val * (symplecticComplexification X).val -
    (symplecticComplexification X).val * (symplecticComplexification Y).val = 0 at hf
  have hX := lemma47ComplexSplitElement_matrix d
  change (symplecticComplexification X).val = _ at hX
  rw [hX] at hf
  exact sub_eq_zero.mp hf

/-- The restriction to the split stabilizer remains surjective after
extension of scalars. -/
theorem lemma47SplitCompactComplexRestriction_surjective : Function.Surjective (lemma47SplitCompactComplexRestriction d) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
      obtain ⟨y, rfl⟩ := lemma47SplitCompactRestriction_surjective d x
      exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

theorem lemma47SplitCompact_reductive :
    RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) :=
  (splitCompactRealization n).real_quotient_reductive (lemma47SplitCompactRestriction d).hom
    (lemma47SplitCompactComplexRestriction_surjective d)

/-- The ambient Lie algebra with compact group the full stabilizer of the split flag. -/
instance (priority := 100) lemma47SplitAmbientPresentation :
    (lemma47SplitAmbientPair d).Presentation := by
  letI : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) :=
    Algebra.FiniteType.of_surjective (lemma47SplitCompactComplexRestriction d).toAlgHom
      (lemma47SplitCompactComplexRestriction_surjective d)
  exact ABPTV.compactRestrictionPresentation
    (P := originalSymplecticCartanPair n) (lemma47SplitCompactPairRestriction d)
    (lemma47SplitCompactComplexRestriction_surjective d) (lemma47SplitCompact_reductive d)

end ClassicalFPP.SectionFour
