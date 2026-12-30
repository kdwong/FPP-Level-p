import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalFibreCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreLie

/-! The full actual inducing line action is the prescribed positive Levi block. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "a₀" => Sum.inl (Sum.inr (Sum.inl i))
local notation "a₁" => Sum.inl (Sum.inr (Sum.inr i))
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- On every element of the actual ordinary Levi, the two defining
coordinates of the actual inducing line transform by exactly the positive
two-dimensional block in the prescribed canonical Levi equivalence. -/
theorem quaternionicResidualRegularFibreCoordinates_levi_action (X : L) (v : (U).V) :
    let Y := (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val
    let z := (E) v
    (E) ((U).action X v) =
      (Y a₀ a₀ * z.1 + Y a₀ a₁ * z.2,
       Y a₁ a₀ * z.1 + Y a₁ a₁ * z.2) := by
  intro Y z
  have h := quaternionicResidualOrdinaryLeviCanonicalEquiv_action s m d X v.val
  change (F) (((U).action X v).val) = Y.mulVec ((F) v.val) at h
  rw [← quaternionicResidualRegularFibreCoordinates_canonical s m i ((U).action X v),
    h, quaternionicResidualRegularFibreCoordinates_canonical_vector s m i v]
  simp [Matrix.mulVec_add, Matrix.mulVec, dotProduct_single, z]

/-- The positive defining block of an actual Levi element, in the same
ordered two complex coordinates as the actual inducing line. -/
def quaternionicResidualOrdinaryPositiveLineMatrix (X : L) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Y := (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val
  !![Y a₀ a₀, Y a₀ a₁; Y a₁ a₀, Y a₁ a₁]

attribute [local irreducible] quaternionicResidualRegularFibreLieHom
  quaternionicResidualRegularFibreMatrixCoordinates

/-- The previously constructed full defining Lie action on the actual
inducing line is exactly its positive canonical Levi block. -/
theorem quaternionicResidualRegularFibreLieHom_canonical (X : L) :
    quaternionicResidualRegularFibreLieHom s m i X =
      quaternionicResidualOrdinaryPositiveLineMatrix s m i X := by
  let E₂ : (U).V ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    quaternionicResidualRegularFibreMatrixCoordinates s m i
  let R := quaternionicResidualOrdinaryPositiveLineMatrix s m i X
  have hE (u : (U).V) : (LinearEquiv.finTwoArrow ℂ ℂ) (E₂ u) = (E) u := by
    simp only [E₂, quaternionicResidualRegularFibreMatrixCoordinates,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v, rfl⟩ := E₂.surjective w
  have h : E₂ ((U).action X v) = R.mulVec (E₂ v) := by
    apply (LinearEquiv.finTwoArrow ℂ ℂ).injective
    rw [hE]
    change (E) ((U).action X v) = ((R.mulVec (E₂ v)) 0, (R.mulVec (E₂ v)) 1)
    refine (quaternionicResidualRegularFibreCoordinates_levi_action s m i X v).trans ?_
    simp [R, quaternionicResidualOrdinaryPositiveLineMatrix, Matrix.mulVec,
      Fin.sum_univ_two, E₂, quaternionicResidualRegularFibreMatrixCoordinates]
  change (quaternionicResidualRegularFibreLieHom s m i X).mulVec (E₂ v) = R.mulVec (E₂ v)
  exact (quaternionicResidualRegularFibreLieHom_action s m i X v).symm.trans h

/-- The actual determinant differential is the trace of the prescribed
positive two-dimensional Levi block, on every original Levi element. -/
theorem quaternionicResidualRegularFibreTrace_canonical (X : L) :
    quaternionicResidualRegularFibreTrace s m i X =
      let Y := (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val
      Y a₀ a₀ + Y a₁ a₁ := by
  rw [quaternionicResidualRegularFibreTrace_matrix,
    quaternionicResidualRegularFibreLieHom_canonical]
  simp [quaternionicResidualOrdinaryPositiveLineMatrix, Matrix.trace, Fin.sum_univ_two]

end ClassicalFPP.SectionFive
