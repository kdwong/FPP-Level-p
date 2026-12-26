import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLineAction

/-! The original full Cartan and its defining line weights under the actual Levi projection. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "E" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "d" => quaternionicResidualRegularParameters s
local notation "Hₛ" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "CC" => quaternionicOrdinaryCartanCoordinates s m

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The prescribed full Cartan lies in the original zero-grade Levi. -/
theorem quaternionicOrdinaryFullCartan_le_levi : h ≤ L := by
  intro X hX
  change ⁅Hₛ, X⁆ = 0
  exact congrArg Subtype.val
    (LieModule.IsTrivial.trivial (quaternionicOrdinarySplitCartanElement s m) (⟨X, hX⟩ : h))

/-- The actual Cartan inclusion into the original ordinary Levi. -/
def quaternionicOrdinaryLeviCartanLift : h →ₗ⁅ℂ⁆ L :=
  LieSubalgebra.inclusion (quaternionicOrdinaryFullCartan_le_levi s m)

/-- The existing Levi equivalence is the restriction of the original
ambient Lie equivalence, on every element of the actual Levi. -/
theorem quaternionicOrdinaryLeviCanonicalEquiv_val (X : L) :
    (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d X).val = (E) X.val := rfl

/-- The positive defining block of a Cartan element is its prescribed
two-coordinate diagonal, under the same original Levi equivalence. -/
theorem quaternionicOrdinaryLeviCartanLift_positiveLineMatrix (H : h) (i : Fin s) :
    quaternionicResidualOrdinaryPositiveLineMatrix s m i (quaternionicOrdinaryLeviCartanLift s m H) =
      !![(CC) H (.inr (.inl i)), 0; 0, (CC) H (.inr (.inr i))] := by
  simp only [quaternionicResidualOrdinaryPositiveLineMatrix]
  rw [quaternionicOrdinaryLeviCanonicalEquiv_val]
  change !![((E) H.val).val (.inl (.inr (.inl i))) (.inl (.inr (.inl i))),
      ((E) H.val).val (.inl (.inr (.inl i))) (.inl (.inr (.inr i)));
    ((E) H.val).val (.inl (.inr (.inr i))) (.inl (.inr (.inl i))),
      ((E) H.val).val (.inl (.inr (.inr i))) (.inl (.inr (.inr i)))] = _
  rw [quaternionicOrdinaryCartan_matrix]
  simp [nativeSignedDiagonal]

private theorem normalized_relative : (N).parabolicData = R := rfl

private theorem relative_projection_cartan (X : (R).parabolic) (H : h) (hX : X.val = H.val) :
    (R).projection X = quaternionicOrdinaryLeviCartanLift s m H := by
  change quaternionicResidualOrdinaryLeviProjection s m d X = _
  let Y := quaternionicOrdinaryLeviCartanLift s m H
  have he : X = ⟨Y.val, adjointCentralizer_le_nonnegative Hₛ Y.property⟩ := Subtype.ext hX
  rw [he]
  exact quaternionicResidualOrdinaryLeviProjection_left s m d Y

attribute [local irreducible] quaternionicResidualOrdinaryRelativeData
  quaternionicResidualOrdinaryNormalizedData

/-- The actual normalized inducing projection is the identity on the
full Cartan, with the prescribed inclusions on both sides. -/
theorem quaternionicOrdinaryProjection_cartan (H : h) :
    (N).parabolicData.projection (quaternionicOrdinaryCartanLift s m H) =
      quaternionicOrdinaryLeviCartanLift s m H := by
  have he := congrArg (fun T : RelativeNormalizedInductionData (P).pairCoordinates M ↦
    ∀ X : T.parabolic, ∀ H : h, X.val = H.val → T.projection X = quaternionicOrdinaryLeviCartanLift s m H)
    (normalized_relative s m)
  exact (he.mpr (relative_projection_cartan s m)) (quaternionicOrdinaryCartanLift s m H) H rfl

end ClassicalFPP.SectionFive
