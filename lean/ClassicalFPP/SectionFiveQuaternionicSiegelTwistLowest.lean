import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminant
import ClassicalFPP.SectionFourCentralWeights
import ClassicalFPP.SectionFourParabolicTwistLowest

/-! The common determinant twist preserves all lowest compact types of the Siegel Levi. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
private local instance siegelTwistLowestOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "H" => quaternionicSiegelGrading p q
local notation "Hc" => (originalQuaternionicCartanEquiv p q).symm H

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing Coord := inferInstance
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)

/-- The prescribed positive compact algebra is contained in the actual Siegel parabolic. -/
theorem quaternionicSiegel_compact_positive :
    positiveRootSubalgebra (D).h (D).positiveElement ≤ (Q).q.comap (P).k.incl := by
  intro X hX
  have hx := (C).compactPositive_le_nonnegativeGrading hX
  change (X : G) ∈ (Q).gradingPart {z : ℂ | 0 ≤ z.re} at hx
  rw [(Q).gradingPart_eq_rootSum] at hx
  change (X : G) ∈ (nonnegativeRootSubalgebra (Q).C.h (Q).grading).toSubmodule
  simpa only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
    Set.mem_ofPred_eq] using hx

/-- Every occurring compact highest weight has the same value on the central Siegel grading. -/
theorem quaternionicSiegel_highestWeights_grading_eq
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType Coord) (ξ η : (C).Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : (C).IsLeviHighestWeight τ ξ) (hη : (C).IsLeviHighestWeight σ η) :
    ξ Hc = η Hc := by
  obtain ⟨u, hu, huT, _⟩ := hξ
  obtain ⟨v, hv, hvT, _⟩ := hη
  have ht : (((Q).leviPair.inclusion ((C).tangent Hc) : (Q).l) : G) = (H).val :=
    ((C).tangent_eq Hc).trans (originalQuaternionicCartanEquiv_project p q H)
  apply occurring_central_tangent_weights_eq Z hZ
    (quaternionicSiegelCompactCoordinate_points p q) ((C).tangent Hc) _ _
    τ σ hτ hσ (ξ Hc) (η Hc) u v hu hv (huT Hc) (hvT Hc)
  · intro Y
    apply Subtype.ext
    change ⁅(((Q).leviPair.inclusion ((C).tangent Hc) : (Q).l) : G), Y.val⁆ = 0
    exact (congrArg (fun z : G ↦ ⁅z, Y.val⁆) ht).trans
      (((Q).mem_levi_iff_grading_lie_eq_zero (x := Y.val)).mp Y.property)
  · intro k
    apply Subtype.ext
    calc
      _ = atPoint k (Q).ambientPair.adjoint
          (((Q).leviPair.inclusion ((C).tangent Hc) : (Q).l) : G) :=
        (atPoint_natural k (Q).l.incl.toLinearMap (Q).levi_adjoint
          ((Q).leviPair.inclusion ((C).tangent Hc))).symm
      _ = atPoint k (Q).ambientPair.adjoint (H).val :=
        congrArg (atPoint k (Q).ambientPair.adjoint) ht
      _ = (H).val := by
        exact (congrArg (LinearMap.tensorComponent k.toLinearMap)
          (quaternionicSiegelCompactLeviAmbientPair_fixes_grading p q)).trans (by simp)
      _ = _ := ht.symm

/-- The determinant cross term is constant on all occurring compact highest weights. -/
theorem quaternionicSiegel_determinant_cross
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType Coord) (ξ η : (C).Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : (C).IsLeviHighestWeight τ ξ) (hη : (C).IsLeviHighestWeight σ η) :
    (D).weightForm κ ξ = (D).weightForm κ η := by
  let W := originalQuaternionicCoordinateWeight p q
  let n : ℝ := (p + q + 1 : ℕ)
  have hfn : (fun _ : Fin p ⊕ Fin q ↦ ((p + q + 1 : ℕ) : ℂ)) =
      n • (fun _ : Fin p ⊕ Fin q ↦ (1 : ℂ)) := by
    funext i
    simp [n, Complex.real_smul]
  have hκ : κ = n • W (fun _ ↦ (1 : ℂ)) :=
    (quaternionicSiegel_determinantWeight p q α β hα hβ i₀ (C)).trans
      ((congrArg W hfn).trans (map_smul (W.restrictScalars ℝ) n _))
  have hf (ζ : (C).Weight) :
      (D).weightForm (W (fun _ ↦ (1 : ℂ))) ζ = (ζ Hc).re := by
    simpa only [Complex.ofReal_one, originalQuaternionicCompactWeightData,
      quaternionicSiegelGrading, W] using
      originalQuaternionicCoordinateForm_real_evaluation p q
        (fun _ : Fin p ⊕ Fin q ↦ (1 : ℝ)) ζ
  have hfκ (ζ : (C).Weight) : (D).weightForm κ ζ = n * (ζ Hc).re := by
    calc
      _ = (D).weightForm (n • W (fun _ ↦ (1 : ℂ))) ζ :=
        congrArg (fun w : (C).Weight ↦ (D).weightForm w ζ) hκ
      _ = n * (D).weightForm (W (fun _ ↦ (1 : ℂ))) ζ :=
        LinearMap.congr_fun ((D).weightForm.map_smul n (W (fun _ ↦ (1 : ℂ)))) ζ
      _ = _ := congrArg (fun r : ℝ ↦ n * r) (hf ζ)
  exact (hfκ ξ).trans ((congrArg (fun z : ℂ ↦ n * z.re)
    (quaternionicSiegel_highestWeights_grading_eq α β hα hβ i₀ Z hZ
      τ σ ξ η hτ hσ hξ hη)).trans (hfκ η).symm)

/-- The determinant twist identifies all lowest compact types in both directions, with every tie retained. -/
theorem quaternionicSiegel_twist_lowest_iff
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType Coord) (ξ : (C).Weight) :
    (C).IsLeviLowest (pairCharacterTwist (χ) Z)
      (characterTwistLeviType (χ).value τ) (ξ + κ) ↔ (C).IsLeviLowest Z τ ξ :=
  parabolicCharacter_lowest_iff (C) (χ) Z
    (quaternionicSiegel_compact_positive α β hα hβ i₀)
    (quaternionicSiegel_determinant_cross α β hα hβ i₀ Z hZ) τ ξ

end ClassicalFPP.SectionFive
