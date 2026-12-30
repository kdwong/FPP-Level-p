import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourSignAmbient
import ClassicalFPP.SectionFourSignPieriRange
import ClassicalFPP.SectionFourSignPieriCompact
import ClassicalFPP.SectionFourSignPlaneExtremal
import ClassicalFPP.SectionFourSignPlaneTensorDegrees
import ClassicalFPP.SectionFourSignPlaneExtremalCoaction
import ClassicalFPP.SectionFourTwoLineFamily
import ClassicalFPP.SectionFourSignPlaneLocalType
import ClassicalFPP.SectionFourZeroSignFibreMultiplicity
import ClassicalFPP.SectionFourZeroMovingAction
import ClassicalFPP.SectionFourZeroSignMovingAction
import ClassicalFPP.SectionFourCentralMovingAction
import ClassicalFPP.SectionFourSignSymmetricDual
import ClassicalFPP.SectionFourSignExteriorDuality
import ClassicalFPP.SectionFourSignExteriorTensorPairing
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.SectionFourSignPieriIsotypic
import ClassicalFPP.SectionFourZeroSignDetectionTensor
import ClassicalFPP.SectionFourZeroSignIsotypic
import ClassicalFPP.SectionFourCentralSignDetectionTensor
import ClassicalFPP.SectionFourCentralOrdinaryNativeExterior
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.BottomLayerApplications

/-! Ambient occurrence, detection from the exterior expression for
the evaluated functional, and local parameter conditions for
the moving sign case of Proposition 4.5. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- A compact circle degree of absolute value at most two has only the
indicated possibilities after fixing the parity of the total degree.
This applies to both exchanges and ends once the corresponding compact
circle actions have been identified. -/
theorem sign_exchange_circle_degrees {d : ℤ} (hd : |d| ≤ 2) :
    (d % 2 = 0 → d = -2 ∨ d = 0 ∨ d = 2) ∧
    (d % 2 = 1 → d = -1 ∨ d = 1) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  constructor <;> omega

/-- In the dual exterior tensor the weight on an axis is its total
exterior degree minus one, the contribution of the determinant twist.
The end circle consequently has degree zero for an even character and
degree `±1` for an odd character. -/
theorem sign_end_circle_degree {I : Type*} [DecidableEq I]
    (S T : Finset I) (i : I) (e : ℤ)
    (he : ((if i ∈ S then (1 : ℤ) else 0) + (if i ∈ T then 1 else 0) - 1) % 2 = e % 2) :
    let d : ℤ := (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0) - 1
    (e % 2 = 0 → d = 0) ∧ (e % 2 = 1 → d = -1 ∨ d = 1) := by
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [hS, hT, if_true, if_false] at he ⊢ <;> omega

/-- The difference of two axis degrees in a tensor of exterior powers is
bounded by two. If a discrete plane contributes a circle weight with
absolute value at least two, its degree has absolute value exactly two. -/
theorem sign_exterior_plane_degree {I : Type*} [DecidableEq I]
    (S T : Finset I) (i k : I) :
    let d : ℤ := (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0) -
      (if k ∈ S then 1 else 0) - (if k ∈ T then 1 else 0)
    |d| ≤ 2 ∧ (2 ≤ |d| → |d| = 2) := by
  have hd : -2 ≤ (if i ∈ S then (1 : ℤ) else 0) + (if i ∈ T then 1 else 0) -
      (if k ∈ S then 1 else 0) - (if k ∈ T then 1 else 0) ∧
      (if i ∈ S then (1 : ℤ) else 0) + (if i ∈ T then 1 else 0) -
        (if k ∈ S then 1 else 0) - (if k ∈ T then 1 else 0) ≤ 2 := by
    split_ifs <;> omega
  exact ⟨abs_le.mpr hd, fun h ↦ le_antisymm (abs_le.mpr hd) h⟩

/-- An exterior tensor with the prescribed second degree, signed
plane degrees and real-line parities lies on the line spanned by the
indicated monomial. `P` labels the chosen positive isotropic axes,
`neg` labels their partners, and `L₀` labels the lines appearing in the
first exterior factor. -/
theorem sign_exterior_extremal_fibre {I V : Type*} [LinearOrder I]
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis I ℂ V)
    (P L L₀ : Finset I) (neg : I → I)
    (hcover : ∀ i, i ∈ P ∨ i ∈ P.image neg ∨ i ∈ L)
    (hdis : Disjoint P L) (hL₀ : L₀ ⊆ L)
    (v : ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ V)
    (hsupport : ∀ q : Finset I × Finset I,
      (b.ExteriorAlgebra.tensorProduct b.ExteriorAlgebra).repr v q ≠ 0 →
      q.2.card = P.card ∧
      (∀ i ∈ P,
        (if i ∈ q.1 then (1 : ℤ) else 0) + (if i ∈ q.2 then 1 else 0) -
          (if neg i ∈ q.1 then 1 else 0) - (if neg i ∈ q.2 then 1 else 0) = 2) ∧
      (∀ i ∈ L,
        ((if i ∈ q.1 then (1 : ℕ) else 0) + (if i ∈ q.2 then 1 else 0)) % 2 =
          if i ∈ L₀ then 1 else 0)) :
    ∃ c : ℂ, v = c • (b.ExteriorAlgebra (P ∪ L₀) ⊗ₜ[ℂ] b.ExteriorAlgebra P) := by
  let B := b.ExteriorAlgebra.tensorProduct b.ExteriorAlgebra
  let q₀ := (P ∪ L₀, P)
  have hu (q : Finset I × Finset I) (hq : B.repr v q ≠ 0) : q = q₀ := by
    obtain ⟨hdeg, hp, hl⟩ := hsupport q hq
    obtain ⟨h₁, h₂⟩ := splitSymplectic_sign_monomials_unique P L L₀ q.1 q.2 neg
      hcover hdis hL₀ hdeg hp hl
    exact Prod.ext h₁ h₂
  refine ⟨B.repr v q₀, ?_⟩
  have hB : B q₀ = b.ExteriorAlgebra (P ∪ L₀) ⊗ₜ[ℂ] b.ExteriorAlgebra P :=
    Module.Basis.tensorProduct_apply' _ _ _
  rw [← hB]
  apply B.repr.injective
  ext q
  by_cases hq : q = q₀
  · subst q
    simp [Module.Basis.repr_self]
  · have hz : B.repr v q = 0 := by by_contra h; exact hq (hu q h)
    simp [Module.Basis.repr_self, hq, hz]

/-- The even exchange coefficients avoid both exceptional parameters on
the nonnegative ray in a moving–fixed exchange. For two moving lines the
sum coefficient avoids the same parameters. -/
theorem moving_sign_even_exchange_parameters {ℓ h x y v : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hv : 0 ≤ v) :
    (|y| ≤ ℓ → 1 < x + v - y ∧ 1 < x + v + y) ∧
      (h ≤ y → 1 < (x + v) + (y + v)) := by
  refine ⟨?_, fun hy ↦ moving_line_sum_gt_one hℓ hgap hx hy hv⟩
  intro hy
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  exact ⟨by linarith, by linarith⟩

/-- The previously constructed even two-line family is regular and
invertible at each real parameter strictly above one. -/
theorem sign_twoLine_even_regular_and_bijective
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (τ : Representation ℂ (typeAGeneralLinearOrthogonalSubgroup (Fin 2)) V)
    (μ₀ : Representation ℂ (typeAGeneralLinearOrthogonalSubgroup (Fin 2)) W)
    {u : ℝ} (hu : 1 < u) :
    let A := evenCoefficientFamily
      ((typeAUpperTriangularSubgroup (Fin 2)).comap
        (typeAGeneralLinearOrthogonalSubgroup (Fin 2)).subtype)
      τ μ₀ (twoLineCompactRotation (Real.pi / 2)) twoLineQuarter_normalizes_intersection
    (∀ φ v, AnalyticAt ℂ (fun w ↦ A w φ v) (u : ℂ)) ∧ Function.Bijective (A (u : ℂ)) := by
  have hp : (1 : ℝ) + u ≠ 0 := by linarith
  have hm : (1 : ℝ) - u ≠ 0 := by linarith
  exact twoLine_even_regular_and_bijective τ μ₀ (u : ℂ) (by exact_mod_cast hp)
    (by exact_mod_cast hm)

/-- The primal detecting type has the two exterior columns complementary
to those of the contragredient detecting type in the Pieri calculation. -/
theorem signDetectingType_complementaryColumns {n s j b : ℕ}
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hj : 0 < j) (hn : n + 1 = 2 * s + j + b) :
    let c := s + j - 1 + b
    let d := s + j - 1
    letI := δ.action
    letI := centralNativeExteriorTensorDetInverse (n + 1) c d
    ∃ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1))
        (Fin δ.dim → ℂ) ((⋀[ℂ]^c (Fin (n + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^d (Fin (n + 1) → ℂ))),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧
        f v = centralExteriorHighestVector (show c ≤ n + 1 by dsimp [c]; omega) ⊗ₜ[ℂ]
          centralExteriorHighestVector (show d ≤ n + 1 by dsimp [d]; omega) := by
  dsimp only
  apply original_compact_exterior_tensor_detInverse_highest_embedding _ _ δ
  simpa only [exteriorColumnWeight_sub_det, signDetectingWeight] using hδ

/-- In positive central rank the moving-sign detecting weight is
realized by an actual rational compact type. -/
theorem exists_signDetectingCompactType {r s j b : ℕ}
    (hj : 0 < j) (hlen : 2 * s + j + b = r) :
    ∃ τ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsHighestWeight τ
        (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))) := by
  cases r with
  | zero => omega
  | succ n =>
    have ha : s + j - 1 + b ≤ n + 1 := by omega
    have hd : s + j - 1 ≤ n + 1 := by omega
    obtain ⟨τ, hτ⟩ := original_compact_exterior_tensor_detInverse_highest_exists ha hd
    exact ⟨τ, by simpa only [exteriorColumnWeight_sub_det, signDetectingWeight] using hτ⟩

section Transfer

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ω" => originalNativeCompactWeight (n + 1)

/-- The bottom-layer compact type of the prescribed ambient weight
occurs in the original Harish--Chandra module. -/
def SignAmbientTypeOccurs
    (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair) (μ : Fin (n + 1) → ℤ)
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀) : Prop :=
  ∃ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
    (D).IsHighestWeight τ (ω (fun a ↦ (Classical.choose hAmbient a : ℂ))) ∧
      τ.Occurs (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction

/-- Once the indicated detecting type in the selected Levi has a sign
opposite to that of the lowest type, Theorem 2.3 gives ambient
indefiniteness. The ambient compact type is supplied by Theorem 2.3.
Its dominance and first-level occurrence are given by the sign weight
calculation. -/
theorem moving_sign_ambient_detection_of_selected_signs
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic (P) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D) Q}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (μ : Fin (n + 1) → ℤ) (hμ : I.weight = ω (fun a ↦ (μ a : ℂ)))
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight +
      Sub.sub (α := C.Weight) (ω (fun a ↦ (Classical.choose hAmbient a : ℂ))) I.weight))
    (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction)
    (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    SignAmbientTypeOccurs X μ hAmbient ∧ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  let ν := Classical.choose hAmbient
  let Δ := Sub.sub (α := C.Weight) (ω (fun a ↦ (ν a : ℂ))) I.weight
  have hΔ : I.weight + Δ = (ω (fun a ↦ (ν a : ℂ)) : C.Weight) :=
    (add_comm I.weight Δ).trans (@sub_add_cancel C.Weight _ (ω (fun a ↦ (ν a : ℂ))) I.weight)
  have hν := Classical.choose_spec hAmbient
  have hdom : C.compactDominant (I.weight + Δ) := by
    rw [hΔ]
    exact originalCompactDominant_of_antitone_anyParabolic (n + 1) C ν hν.1
  obtain ⟨_, _, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨τ, hτ, hocc⟩ := (comparison σ Δ hσ hσweight hdom).1
  refine ⟨⟨τ, hΔ ▸ hτ, hocc⟩, ?_⟩
  exact I.first_level_indefinite h23 H hH b hb σ τ Δ hσ hσweight hdom hτ
    (hν.2.2.2 I.lowestType τ (hμ ▸ I.highest) (hΔ ▸ hτ)) u v hopposite

/-- The indefiniteness consequence of the specified ambient detection. -/
theorem moving_sign_first_level_of_selected_signs
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic (P) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D) Q}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (μ : Fin (n + 1) → ℤ) (hμ : I.weight = ω (fun a ↦ (μ a : ℂ)))
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight +
      Sub.sub (α := C.Weight) (ω (fun a ↦ (Classical.choose hAmbient a : ℂ))) I.weight))
    (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction)
    (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) :=
  (moving_sign_ambient_detection_of_selected_signs I h23 μ hμ hAmbient H hH b hb σ hσ
    hσweight u v hopposite).2

end Transfer

end ClassicalFPP.SectionFour
