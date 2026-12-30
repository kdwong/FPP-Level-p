import ClassicalFPP.SectionFourOriginalPositiveCharacters
import ClassicalFPP.SectionFourCharacterTwistTypes

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem highestVector_twist_iff
    {V T N : Type*} [AddCommGroup V] [Module ℂ V]
    (a a' : N → V → V) (t : T → N) (p : N → Prop)
    (d : N → ℂ) (η κ : T → ℂ)
    (ha : ∀ Y v, a' Y v = a Y v + d Y • v)
    (ht : ∀ H, d (t H) = κ H) (hp : ∀ Y, p Y → d Y = 0) (v : V) :
    (v ≠ 0 ∧ (∀ H, a' (t H) v = (η H + κ H) • v) ∧
      ∀ Y, p Y → a' Y v = 0) ↔
    (v ≠ 0 ∧ (∀ H, a (t H) v = η H • v) ∧ ∀ Y, p Y → a Y v = 0) := by
  have he H : a' (t H) v = a (t H) v + κ H • v := by rw [ha, ht]
  have hn Y (hY : p Y) : a' Y v = a Y v := by rw [ha, hp Y hY, zero_smul, add_zero]
  constructor
  · rintro ⟨hv, hT, hN⟩
    refine ⟨hv, fun H ↦ ?_, fun Y hY ↦ (hn Y hY).symm.trans (hN Y hY)⟩
    exact add_right_cancel ((he H).symm.trans ((hT H).trans (add_smul _ _ _)))
  · rintro ⟨hv, hT, hN⟩
    refine ⟨hv, fun H ↦ ?_, fun Y hY ↦ (hn Y hY).trans (hN Y hY)⟩
    exact (he H).trans ((congrArg (fun w : V ↦ w + κ H • v) (hT H)).trans
      (add_smul _ _ _).symm)

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "D" => originalNativeCompactWeightData n
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)
local notation "χ" => originalCommonDeterminantCharacter n μ

/-- A specified nonzero highest-weight vector for the original compact
Levi Cartan and positive compact tangent directions. -/
def OriginalLeviHighestVector (C : BottomLayerCartan (D) (Q))
    (σ : LeviCompactType B) (η : C.Weight) (v : Fin σ.dim → ℂ) : Prop :=
  v ≠ 0 ∧ (∀ T, LinearMap.tensorComponent (tangentFunctional B (C.tangent T))
    (σ.action.coact v) = η T • v) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      (Q).ambientPair.inclusion Y ∈
        (positiveRootSubalgebra (D).h (D).positiveElement).map (originalSymplecticCartanPair n).k.incl →
          LinearMap.tensorComponent (tangentFunctional B Y) (σ.action.coact v) = 0

/-- The actual common determinant twist preserves the highest-weight
vectors and adds its computed compact Cartan weight. This equivalence
holds for every original compact Levi type. -/
theorem originalCommonTwist_highestVector_iff (C : BottomLayerCartan (D) (Q))
    (σ : LeviCompactType B) (η : C.Weight) (v : Fin σ.dim → ℂ) :
    OriginalLeviHighestVector n μ hμ hc C (characterTwistLeviType (χ).value σ)
      (η + originalCommonDeterminantWeight n μ hμ hc C) v ↔
        OriginalLeviHighestVector n μ hμ hc C σ η v := by
  let κ := originalCommonDeterminantWeight n μ hμ hc C
  have hact (Y : AlgebraicGroupLieAlgebra ℂ B) (v : Fin σ.dim → ℂ) :
      LinearMap.tensorComponent (tangentFunctional B Y)
        ((characterTwistLeviType (χ).value σ).action.coact v) =
      LinearMap.tensorComponent (tangentFunctional B Y) (σ.action.coact v) +
        (χ).differential ((Q).leviPair.inclusion Y) • v := by
    letI := σ.action
    have he := differential_twist (χ).value Y v
    rw [TauCeti.Comodule.coactComponent_apply] at he
    have ht : (χ).differential ((Q).leviPair.inclusion Y) =
        tangentFunctional B Y ((χ).value : B) := (χ).tangent Y
    exact he.trans (congrArg (fun z : ℂ ↦
      LinearMap.tensorComponent (tangentFunctional B Y) (σ.action.coact v) + z • v) ht.symm)
  exact highestVector_twist_iff
    (fun Y v ↦ LinearMap.tensorComponent (tangentFunctional B Y) (σ.action.coact v))
    (fun Y v ↦ LinearMap.tensorComponent (tangentFunctional B Y)
      ((characterTwistLeviType (χ).value σ).action.coact v))
    C.tangent
    (fun Y ↦ (Q).ambientPair.inclusion Y ∈
      (positiveRootSubalgebra (D).h (D).positiveElement).map (originalSymplecticCartanPair n).k.incl)
    (fun Y ↦ (χ).differential ((Q).leviPair.inclusion Y)) η κ hact
    (fun _ ↦ rfl)
    (fun Y hY ↦ originalLeviCharacter_positive_eq_zero n μ hμ hc (χ) Y hY) v

theorem originalCommonTwist_highestWeight_iff (C : BottomLayerCartan (D) (Q))
    (σ : LeviCompactType B) (η : C.Weight) :
    C.IsLeviHighestWeight (characterTwistLeviType (χ).value σ)
      (η + originalCommonDeterminantWeight n μ hμ hc C) ↔
        C.IsLeviHighestWeight σ η := by
  change (∃ v, OriginalLeviHighestVector n μ hμ hc C
      (characterTwistLeviType (χ).value σ) (η + originalCommonDeterminantWeight n μ hμ hc C) v) ↔
    ∃ v, OriginalLeviHighestVector n μ hμ hc C σ η v
  exact exists_congr (fun v ↦ originalCommonTwist_highestVector_iff n μ hμ hc C σ η v)

end ClassicalFPP.SectionFour
