import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourZeroFactorLowest
import ClassicalFPP.SectionFourZeroGradeTransport
import ClassicalFPP.SectionFourZeroPrescribedWeight
import ClassicalFPP.SectionFourAdaptedLeviForm

/-! The prescribed lowest type of the same selected residual symplectic representation. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private theorem transfer_compact_minimum {A B M W : Type}
    (f : A → B) (p : M → B → Prop) (q : B → W → Prop)
    {r : A → Prop} {c c' : M} {x y : W}
    (he : c' = c) (hw : x = y) (h : ∃ a, r a ∧ p c (f a) ∧ q (f a) x) :
    ∃ b, p c' b ∧ q b y := by
  subst c' y
  obtain ⟨a, _, ha, hx⟩ := h
  exact ⟨f a,ha,hx⟩

private abbrev sourceOfEquality {A : Type} {a b : A} (_ : a = b) := a

section CompactTransport

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] {U : GKCoordinates A g₁} [U.Presentation]
  {W : GKCoordinates B g₂} [R : W.Presentation]
  {φ : A →ₐc[ℂ] B} {j : g₂ →ₗ⁅ℂ⁆ g₁}
  {hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D)}
  {ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z)}
  {hp : AlgebraicPointsSeparate B} {Z : Representations.{0} U}

variable {ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra}


private abbrev compactSource (h : TransportedAction.Compact U W φ j hi ha hp Z ht) :
    TauCeti.Comodule ℂ B Z.V := sourceOfEquality h

private theorem compact_minimum_of_transport {S D M : Type}
    (e : TransportedAction.Compact U W φ j hi ha hp Z ht)
    (f : S → D) (p : TauCeti.Comodule ℂ B Z.V → D → Prop) (q : D → M → Prop)
    {r : S → Prop} {x y : M}
    (hw : x = y)
    (h : ∃ a, r a ∧ p (corestrictRationalComodule φ.toCoalgHom Z.coaction) (f a) ∧ q (f a) x) :
    ∃ b, p (compactSource e) b ∧ q b y :=
  transfer_compact_minimum f p q (r := r) e hw h

end CompactTransport

private abbrev zeroGradeRealizedCoaction {r : ℕ} (d : Fin r → ℝ) (hd : d = 0)
    (W : Representations.{0} (originalGradedLeviPair r d)) (hW : W.IsHarishChandra) :=
  compactSource (zeroGradeObject_compactAction d hd W hW)

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "Z" => I.selectedLevi h23
local notation "c" => signedContent μ
local notation "e" => zeroContentProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inr
local notation "r" => (contentLevelIndexSet c 0).card
local notation "Q" => originalContentParabolic n μ hμ hc

/-- The genuine tensor factors of the untwisted selected fine Levi;
the second factor is exactly the zero-content factor. -/
abbrev OriginalContentSelectedZeroFactors :=
  LeviTensorFactors c (e)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    ((Q).leviPairConjugation C.realAdjoint) (Z).inducing
local notation "Factors" => OriginalContentSelectedZeroFactors n μ hμ hc C X I h23

/-- The actual selected residual factor exists, with the exact rational
and differentiated tensor actions. -/
theorem originalContentSelectedZero_factors_exist
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) : Nonempty (Factors) := by
  obtain ⟨b, hb⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I h23).mp ⟨H, hH⟩
  exact originalAdaptedLevi_factors_exist μ hμ c hc (originalContentGrading_adapted n μ hμ)
    (e) _ (zeroContentProductAxes_abs_disjoint c) C.realAdjoint
    (Z).inducing (Z).irreducible ((Z).inducing.admissible (Z).harishChandra) b hb

set_option maxHeartbeats 950000 in
private theorem originalContentSelectedZero_minimum_on_factor (S : Factors) :
    let f := zeroGradeCoordinateEquiv (c₀) (zeroContentProductAxes_zero_grading c)
    let C₀ := originalNativeCompactWeightData r
    ∃ σ : CompactType (compactLeviCoordinateAlgebra r (c₀)),
      σ.Occurs S.W.coaction ∧
      C₀.IsLowest (corestrictRationalComodule f.toBialgHom.toCoalgHom S.W.coaction)
        (zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c) σ) ∧
      C₀.IsHighestWeight (zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c) σ)
        (originalNativeCompactWeight r
          (originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr)) := by
  let U := S.Y.V
  let W := S.W.V
  let lowest := originalContent_zeroFactor_lowest n μ hμ hc C (U := U) (W := W)
  let forFactors := lowest S.Y.coaction S.W.coaction
  let forSelected := forFactors (Z).inducing
  let forCompactType := forSelected S.E S.E_bijective (Z).lowestType (Z).lowestWeight
  exact forCompactType (Z).lowest

/-- The compact coaction on the selected zero factor in the original symplectic coordinates. -/
abbrev originalContentSelectedZero_coaction (S : Factors) :=
  zeroGradeRealizedCoaction (c₀) (zeroContentProductAxes_zero_grading c) S.W S.W_harishChandra

private theorem selectedZero_weight_eq
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) :
    originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr =
      (fun i ↦ (zeroContentFibreWeight μ i : ℂ)) := by
  have hshift : originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) =
      (Z).lowestWeight + C.noncompactShift := hI.symm.trans (Z).weight_shift
  have hcoord := originalContent_zero_prescribed_coordinates n μ hμ hc C (Z).lowestWeight hshift
  funext i
  have h := congrArg (originalNativeCompactWeightCoordinates n (Z).lowestWeight)
    (zeroContentProductAxes_zero c i)
  exact h.trans (hcoord i)

set_option maxHeartbeats 970000 in
/-- The prescribed full-Levi minimum gives a lowest type of the selected
residual representation with the specified zero-fibre highest weight. -/
theorem originalContentSelectedZero_prescribed_lowest
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors) :
    ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest
        (originalContentSelectedZero_coaction n μ hμ hc C X I h23 S) δ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (zeroContentFibreWeight μ i : ℂ))) := by
  let D := originalNativeCompactWeightData r
  let θ := zeroGradeCompactType (c₀) (zeroContentProductAxes_zero_grading c)
  exact compact_minimum_of_transport
    (zeroGradeObject_compactAction (c₀) (zeroContentProductAxes_zero_grading c) S.W
      S.W_harishChandra)
    θ
    (fun ρ σ ↦ D.IsLowest (V := S.W.V) ρ σ)
    (fun σ y ↦ D.IsHighestWeight σ (originalNativeCompactWeight r y))
    («r» := fun σ ↦ σ.Occurs S.W.coaction)
    (selectedZero_weight_eq n μ hμ hc C X I h23 hI)
    (originalContentSelectedZero_minimum_on_factor n μ hμ hc C X I h23 S)

end ClassicalFPP.SectionFour
