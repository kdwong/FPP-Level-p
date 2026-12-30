import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLineAction
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricScalar

/-! The actual inducing-line action on every original split direction.

The regular grading defines the ordinary Levi. An arbitrary real split
direction belongs to that same Levi and acts on each defining line with
its prescribed scalar. Draft awaiting its first examination.
-/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "E" => quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv s m
local notation "Φ" => (E).trans (Q)
local notation "H" => fun t : Fin s → ℝ ↦
  (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t

section MatrixBrackets
attribute [local instance] LieRing.ofAssociativeRing

private theorem originalSplitDirection_matrix (t : Fin s → ℝ) :
    ((Φ) (H t)).val = Matrix.diagonal
      (fun a ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m t a : ℂ)) := by
  have he : (E) (H t) = (quaternionicResidualSplitElement s m t).val := by
    change quaternionicSymplecticComplexificationMap ε (H t) = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  change ((Q) ((E) (H t))).val = _
  rw [he]
  exact quaternionicOrdinaryCanonicalLieEquiv_split s m t

/-- Every original split direction lies in the Levi of the fixed regular
grading. This includes directions with zero coordinates. -/
def quaternionicResidualOrdinarySplitLeviElement (t : Fin s → ℝ) : L :=
  ⟨H t, by
    unfold quaternionicResidualOrdinaryLevi
    change ⁅H d, H t⁆ = 0
    apply (Φ).injective
    have hc : ⁅(Φ) (H d), (Φ) (H t)⁆ = 0 := by
      apply Subtype.ext
      change ⁅((Φ) (H d)).val, ((Φ) (H t)).val⁆ = 0
      simp only [originalSplitDirection_matrix]
      simp [Ring.lie_def, Matrix.diagonal_mul_diagonal', mul_comm]
    exact ((Φ).map_lie (H d) (H t)).trans (hc.trans ((Φ).map_zero).symm)⟩

/-- The element of the original Levi retains the exact canonical
diagonal of its prescribed real split direction. -/
theorem quaternionicResidualOrdinarySplitLeviElement_coordinates (t : Fin s → ℝ) :
    (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d
      (quaternionicResidualOrdinarySplitLeviElement s m t)).val.val = Matrix.diagonal
        (fun a ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m t a : ℂ)) := by
  change ((Φ) (H t)).val = _
  exact originalSplitDirection_matrix s m t

end MatrixBrackets

attribute [local irreducible] quaternionicResidualOrdinarySplitLeviElement

variable (i : Fin s)
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "C" => quaternionicResidualRegularFibreCoordinates s m i

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
set_option maxHeartbeats 400000 in
/-- On each actual defining inducing line, every original split direction
acts by its corresponding coordinate. -/
theorem quaternionicResidualOrdinaryFibre_arbitrary_split_action
    (t : Fin s → ℝ) (v : (U).V) :
    (U).action (quaternionicResidualOrdinarySplitLeviElement s m t) v = (t i : ℂ) • v := by
  let A := Fin m ⊕ (Fin s ⊕ Fin s)
  let a₀ : A ⊕ A := .inl (.inr (.inl i))
  let a₁ : A ⊕ A := .inl (.inr (.inr i))
  let X := quaternionicResidualOrdinarySplitLeviElement s m t
  let M : Matrix (A ⊕ A) (A ⊕ A) ℂ :=
    (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val.val
  let D : Matrix (A ⊕ A) (A ⊕ A) ℂ := Matrix.diagonal
    (fun a ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m t a : ℂ))
  let F : Matrix (A ⊕ A) (A ⊕ A) ℂ → (ℂ × ℂ) → ℂ × ℂ := fun Y w ↦
    (Y a₀ a₀ * w.1 + Y a₀ a₁ * w.2,
     Y a₁ a₀ * w.1 + Y a₁ a₁ * w.2)
  have h : (C) ((U).action X v) = F M ((C) v) :=
    quaternionicResidualRegularFibreCoordinates_levi_action s m i X v
  have hd : F M ((C) v) = F D ((C) v) :=
    congrArg (fun Y : Matrix (A ⊕ A) (A ⊕ A) ℂ ↦ F Y ((C) v))
      (quaternionicResidualOrdinarySplitLeviElement_coordinates s m t)
  have hs (w : ℂ × ℂ) : F D w = (t i : ℂ) • w := by
    rcases w with ⟨w₀, w₁⟩
    simp [F, D, a₀, a₁, Matrix.diagonal_apply, quaternionicOrdinaryCanonicalSplitEigenvalues,
      quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights,
      Prod.smul_mk, smul_eq_mul]
    constructor <;> intro he <;> cases (Sum.inr.inj he)
  exact (C).injective (h.trans (hd.trans ((hs ((C) v)).trans
    ((C).map_smul (t i : ℂ) v).symm)))

/-- The raw symmetric coefficient has its actual homogeneous degree
on every original split direction. -/
theorem quaternionicResidualOrdinarySymmetricLine_arbitrary_split_action
    (k : ℕ) (t : Fin s → ℝ)
    (v : (quaternionicResidualOrdinarySymmetricLine s m i k).V) :
    (quaternionicResidualOrdinarySymmetricLine s m i k).action
      (quaternionicResidualOrdinarySplitLeviElement s m t) v =
      ((k : ℂ) * (t i : ℂ)) • v :=
  Representations.symmetricHomogeneous_action_scalar U k
    (quaternionicResidualOrdinarySplitLeviElement s m t) (t i : ℂ)
    (quaternionicResidualOrdinaryFibre_arbitrary_split_action s m i t) v

/-- The original line determinant differential is twice the prescribed
coordinate on every split direction. -/
theorem quaternionicResidualRegularFibreTrace_arbitrary_split (t : Fin s → ℝ) :
    quaternionicResidualRegularFibreTrace s m i
      (quaternionicResidualOrdinarySplitLeviElement s m t) = 2 * (t i : ℂ) := by
  rw [quaternionicResidualRegularFibreTrace_canonical,
    quaternionicResidualOrdinarySplitLeviElement_coordinates]
  simp [quaternionicOrdinaryCanonicalSplitEigenvalues,
    quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights, two_mul]

private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- The degree-compensated actual line coefficient has scalar exponent
`2*x*t(i)` on every original split direction, in every symmetric degree. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLine_arbitrary_split_action
    (k : ℕ) (x : ℝ) (t : Fin s → ℝ)
    (v : (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).V) :
    (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action
      (quaternionicResidualOrdinarySplitLeviElement s m t) v =
      (2 * (x : ℂ) * (t i : ℂ)) • v := by
  apply Representations.symmetricHomogeneous_twist_action_scalar U
    (quaternionicResidualRegularFibre_finrank s m i) k
    (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2))
    (quaternionicResidualOrdinarySplitLeviElement s m t) (t i : ℂ) (x : ℂ)
    (quaternionicResidualOrdinaryFibre_arbitrary_split_action s m i t)
  rw [quaternionicResidualOrdinaryLineParameter_differential]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rfl

end ClassicalFPP.SectionFive
