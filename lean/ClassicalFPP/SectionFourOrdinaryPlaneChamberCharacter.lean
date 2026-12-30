import ClassicalFPP.PositiveCartanConjugateCharacter
import ClassicalFPP.SectionFourOrdinaryPlanePermutation
import ClassicalFPP.SectionFourOrdinaryPlaneQuotientParameter
import ClassicalFPP.SectionFourCentralCompactProjection
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFourCommonNativeCharacter
import ClassicalFPP.SectionFourNativeChamberCharacter

/-! The single central character of the refined ordinary chambers. -/

noncomputable section

open CategoryTheory Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.OrdinaryInduction
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices (Fib)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation "e" => centralOrdinaryPlanePermutationCartan hs
local notation "f" => centralOrdinaryPlanePermutationAdjoint hs
local notation "s₀" => (fun _ : Fin s ↦ true)

variable (J : SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))

private theorem ordinaryPlanePermutation_grading (ε : Fin s → Bool) :
    e ε J.ordinaryGrading = J.ordinaryGrading := by
  obtain ⟨x, hx⟩ := centralOrdinaryGrading_exists_realSplit hs hpos η hη hlen hform J
  have hcoord (i : Fin n) : z J.ordinaryGrading i = (x.val i : ℂ) := by
    rw [centralCommonCartanCoordinates_apply, hx, centralCommonCoordinates_realSplit,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
  apply (z).injective
  rw [centralOrdinaryPlanePermutationCartan_coordinates]
  funext i
  simp only [Function.comp_apply, hcoord]
  exact congrArg Complex.ofReal (centralSplitFunction_eq_of_axis_eq s hs x _ _
    (centralOrdinaryPlanePermutation_splitAxis hs ε i))

private theorem ordinaryPlane_splitProjection_coordinates (H : h) :
    (J.splitProjection H.val).val.val = centralInvariantLift s hs (z H) := by
  let θ := complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))
  have hθ : ((G).thetaCartan H).val = θ H.val := (G).theta_include H
  have hπ := congrArg Subtype.val (J.splitProjection_cartan H)
  change (J.splitProjection H.val).val.val =
    (1 / 2 : ℂ) • (H.val - ((G).thetaCartan H).val) at hπ
  have hcoord : z H = (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag := by
    funext i
    exact centralCommonCartanCoordinates_apply s hs H i
  have hcompact := centralCommonCartan_theta_average s hs H
  have hsum := centralCommonCartan_decomposition s hs H
  rw [← hcoord] at hcompact hsum
  calc
    _ = (1 / 2 : ℂ) • (H.val - θ H.val) := by rw [hπ, hθ]
    _ = H.val - centralAntiLift s hs (z H) := by
      rw [← hcompact]
      module
    _ = _ := by rw [hsum]; abel

private theorem ordinaryPlanePermutation_splitProjection (ε : Fin s → Bool) (H : h) :
    J.splitProjection (e ε H).val = J.splitProjection H.val := by
  apply Subtype.ext
  apply Subtype.ext
  rw [ordinaryPlane_splitProjection_coordinates hs hpos η hη hlen hform J,
    ordinaryPlane_splitProjection_coordinates hs hpos η hη hlen hform J,
    centralOrdinaryPlanePermutationCartan_coordinates]
  apply (centralCommonCoordinates s hs).injective
  apply Subtype.ext
  refine (centralInvariantLift_coordinates s hs (z H ∘ centralOrdinaryPlanePermutation hs ε)).trans
    (Eq.trans ?_ (centralInvariantLift_coordinates s hs (z H)).symm)
  apply congrArg (fun v : Fin n → ℂ ↦ Matrix.diagonal (nativeSignedDiagonal v))
  funext i
  have hcoord : centralInvariantComponent s hs (z H ∘ centralOrdinaryPlanePermutation hs ε) i =
      centralInvariantComponent s hs (z H) (centralOrdinaryPlanePermutation hs ε i) := by
    simp only [centralInvariantComponent, Function.comp_apply,
      centralOrdinaryPlanePermutation_commutes hs ε i]
  rw [hcoord]
  rcases centralOrdinaryPlanePermutation_eq_or_paired hs ε i with he | he
  · rw [he]
  · rw [he, centralInvariantComponent_paired]

/-- Changing the orientations of the discrete planes preserves the
refined Harish--Chandra character. All chambers are obtained from one
fixed chamber by the actual compact plane reflections. -/
theorem centralOrdinaryPlane_exists_refinedCharacter
    (ν : Module.Dual ℂ (G).splitSpace) :
    ∃ (H₀ : (Fin s → Bool) → h)
      (hreg : ∀ ε (β : (h).root), (β.1 (H₀ ε)).re ≠ 0)
      (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ),
      (∀ ε, positiveRootSubalgebra h (H₀ ε) ≤ J.data.outer.parabolicData.parabolic) ∧
      (∀ ε (β : (h).root), 0 < (β.1 (H₀ ε)).re ↔
        0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
          0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re) ∧
      ∀ ε, (PositiveCartan.mk h (H₀ ε) (hreg ε)).centralCharacter
        (centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν ε) = χ := by
  obtain ⟨H, hHreg, _, hHsign⟩ :=
    centralOrdinary_exists_refined_positive_system hs hpos η hη hlen hform J s₀
  let H₀ (ε : Fin s → Bool) := e ε H
  choose F hF hspace using centralOrdinaryPlanePermutationAdjoint_rootEquiv hs
  have hreg (ε : Fin s → Bool) (β : (h).root) : (β.1 (H₀ ε)).re ≠ 0 := by
    obtain ⟨α, rfl⟩ := (F ε).surjective β
    change ((F ε α).1 (e ε H)).re ≠ 0
    rw [hF ε α H]
    exact hHreg α
  have hZ (ε : Fin s → Bool) (α : (h).root) (hα : (α.1 J.ordinaryGrading).re = 0) :
      α.1 (e ε (centralOrdinaryPlaneOrientation hs ε)) =
        α.1 (centralOrdinaryPlaneOrientation hs s₀) := by
    obtain ⟨q, hq⟩ :=
      centralOrdinaryZeroRoot_plane_coordinates hs hpos η hη hlen hform J α hα
    have hd := centralOrdinaryPlanePermutationCartan_difference hs ε
      (centralOrdinaryPlaneOrientation hs ε) q
    have hε := centralOrdinaryPlaneOrientation_difference hs ε q
    have hdiff : z (e ε (centralOrdinaryPlaneOrientation hs ε)) (centralOrdinaryPlaneAxis hs q) -
        z (e ε (centralOrdinaryPlaneOrientation hs ε)) (centralOrdinaryPlaneAxis hs q).rev =
        z (centralOrdinaryPlaneOrientation hs s₀) (centralOrdinaryPlaneAxis hs q) -
          z (centralOrdinaryPlaneOrientation hs s₀) (centralOrdinaryPlaneAxis hs q).rev := by
      rw [centralOrdinaryPlaneOrientation_difference hs s₀ q, if_pos rfl, hd]
      by_cases he : ε q = true
      · rw [if_pos he, hε, if_pos he]
      · rw [if_neg he, ← neg_sub, hε, if_neg he, neg_neg]
    rcases hq with hq | hq
    · rw [hq, hq, hdiff]
    · rw [hq, hq, ← neg_sub, hdiff, neg_sub]
  have hsign (ε : Fin s → Bool) (β : (h).root) : 0 < (β.1 (H₀ ε)).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
        0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re := by
    obtain ⟨α, rfl⟩ := (F ε).surjective β
    have hY : (F ε α).1 J.ordinaryGrading = α.1 J.ordinaryGrading := by
      simpa only [ordinaryPlanePermutation_grading hs hpos η hη hlen hform J ε] using
        hF ε α J.ordinaryGrading
    change 0 < ((F ε α).1 (e ε H)).re ↔ _
    rw [hF ε α H, hHsign α, hY]
    by_cases hz : (α.1 J.ordinaryGrading).re = 0
    · have htrans : (F ε α).1 (centralOrdinaryPlaneOrientation hs ε) =
          α.1 (centralOrdinaryPlaneOrientation hs s₀) := calc
        _ = α.1 (e ε (centralOrdinaryPlaneOrientation hs ε)) := by
          exact (congrArg (F ε α).1
            (centralOrdinaryPlanePermutationCartan_involutive hs ε
              (centralOrdinaryPlaneOrientation hs ε)).symm).trans
                (hF ε α (e ε (centralOrdinaryPlaneOrientation hs ε)))
        _ = _ := hZ ε α hz
      rw [htrans]
    · simp only [hz, false_and]
  let initialCartan : PositiveCartan g := PositiveCartan.mk h H hHreg
  let lam := centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν
  refine ⟨H₀, hreg, initialCartan.centralCharacter (lam s₀), ?_, hsign, ?_⟩
  · intro ε
    rw [J.outer_parabolic]
    exact (PositiveCartan.refining_positiveRoot_inclusions h J.ordinaryGrading
      (centralOrdinaryPlaneOrientation hs ε) (H₀ ε) (hsign ε)).2
  · intro ε
    let C' : PositiveCartan g := PositiveCartan.mk h (H₀ ε) (hreg ε)
    have hm := positiveRootSubalgebra_comap_of_complex_lieEquiv (f ε) h h
      (planePermutationAdjoint_maps_cartan hs ε) H
    have hn (X : positiveRootSubalgebra h H) : f ε X.val ∈ positiveRootSubalgebra h (H₀ ε) :=
      hm.le X.property
    have hrho (X : h) : C'.rho (e ε X) = initialCartan.rho X :=
      PositiveCartan.rho_eval_transport initialCartan C' (F ε) (e ε) rfl (hF ε) X
    have hlam (X : h) : lam ε (e ε X) = lam s₀ X := by
      simp only [lam, centralOrdinaryPlaneInfinitesimalParameter_apply,
        ordinaryPlanePermutation_splitProjection hs hpos η hη hlen hform J,
        if_true]
      apply congrArg (fun t : ℂ ↦ ν (J.splitProjection X.val) + (1 / 2 : ℂ) * t)
      apply Finset.sum_congr rfl
      intro q _
      have hd := centralOrdinaryPlanePermutationCartan_difference hs ε X q
      cases he : ε q
      · simp only [he, Bool.false_eq_true, if_false] at hd ⊢
        rw [← neg_sub, hd, neg_sub]
      · simp only [he, if_true] at hd ⊢
        exact hd
    symm
    refine PositiveCartan.centralCharacter_eq_of_conjugate_shiftedWeight h H (H₀ ε) hHreg (hreg ε)
      (f ε) (e ε) (fun X ↦ (centralOrdinaryPlanePermutationCartan_val hs ε X).symm) hn
      (centralOrdinaryPlanePermutationAdjoint_center hs ε) (lam s₀) (lam ε) ?_
    intro X
    change lam ε (e ε X) + C'.rho (e ε X) = lam s₀ X + initialCartan.rho X
    rw [hlam, hrho]

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000 in
/-- The infinitesimal character on the specified ordinary quotient
is represented by the split parameter with the prescribed
half-differences on the discrete planes. -/
theorem centralOrdinaryPlaneQuotient_infinitesimalParameter
    {Z : Representations.{0} J.leviPair} {γ : GroupLike ℂ O}
    (R : DiscretePlaneTensorRealization Z (fun _ : I ↦ 2)
      (LinearLeviCoordinates.plane (Fib) (P) (C)) (C).compact γ)
    (ν : Module.Dual ℂ (G).splitSpace)
    {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (q : J.data.ordinaryFrom Z ν ⟶ X) (hq : Function.Surjective (Representations.linearMap q)) :
    ∃ (H : h) (hreg : ∀ (β : (h).root), (β.1 H).re ≠ 0),
      HasInfinitesimalCharacter X.action ((PositiveCartan.mk h H hreg).centralCharacter
        (centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν s₀)) := by
  obtain ⟨H, hreg, χ, hn, hsign, hχ⟩ :=
    centralOrdinaryPlane_exists_refinedCharacter hs hpos η hη hlen hform J ν
  have hAll := @centralOrdinaryPlaneQuotient_hasInfinitesimalCharacter n s j b
    hs hpos η hη hlen hform J Z γ R ν H hreg hn hsign χ hχ
  refine ⟨H s₀, hreg s₀, ?_⟩
  rw [hχ]
  refine @hAll X ?_ ?_
  all_goals with_reducible assumption

/-- The same ordinary quotient has its computed infinitesimal character
in the native Cartan. On every line the native weight coordinate is the
original real inducing exponent. -/
theorem centralOrdinaryPlaneQuotient_nativeParameter
    {Z : Representations.{0} J.leviPair} {γ : GroupLike ℂ O}
    (R : DiscretePlaneTensorRealization Z (fun _ : I ↦ 2)
      (LinearLeviCoordinates.plane (Fib) (P) (C)) (C).compact γ)
    (ν : Module.Dual ℂ (G).splitSpace)
    {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (q : J.data.ordinaryFrom Z ν ⟶ X) (hq : Function.Surjective (Representations.linearMap q)) :
    let lam := (centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν s₀).comp
      (centralNativeFullCartanEquiv s hs).toLinearMap
    ∃ (H : originalNativeFullCartan n)
      (hreg : ∀ (β : (originalNativeFullCartan n).root), (β.1 H).re ≠ 0),
      HasInfinitesimalCharacter X.action ((PositiveCartan.mk _ H hreg).centralCharacter lam) ∧
      ∀ i : centralOrdinaryLineIndices (n := n) s,
        ((originalNativeFullWeightBasis n).repr lam (signOrdinaryLineAxis s hs i)).re =
          centralOrdinaryFactorExponent hs hpos η hη hlen hform ν i.val := by
  intro lam
  obtain ⟨H, hH, hχ⟩ :=
    centralOrdinaryPlaneQuotient_infinitesimalParameter hs hpos η hη hlen hform
      J (Z := Z) (γ := γ) R ν (X := X) q hq
  let «λ₁» := centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν s₀
  obtain ⟨hH', hχ'⟩ := commonNativeParameter_hasInfinitesimalCharacter hs X.action H hH «λ₁» hχ
  refine ⟨(centralNativeFullCartanEquiv s hs).symm H, hH', hχ', fun i ↦ ?_⟩
  exact (congrArg Complex.re
    (commonNativeParameter_weightCoordinate hs «λ₁» (signOrdinaryLineAxis s hs i))).trans
      (centralOrdinaryPlaneInfinitesimalParameter_line hs hpos η hη hlen hform J ν s₀ i)

/-- Every ordinary line of the prescribed quotient inherits the gap
of its real absolute infinitesimal spectrum. This applies with the
native positive system attached to its lowest type. -/
theorem centralOrdinaryPlaneQuotient_line_gap
    {Z : Representations.{0} J.leviPair} {γ : GroupLike ℂ O}
    (R : DiscretePlaneTensorRealization Z (fun _ : I ↦ 2)
      (LinearLeviCoordinates.plane (Fib) (P) (C)) (C).compact γ)
    (ν : Module.Dual ℂ (G).splitSpace)
    {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (q : J.data.ordinaryFrom Z ν ⟶ X) (hq : Function.Surjective (Representations.linearMap q))
    (v : X.V) (hv : v ≠ 0)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.action
      ((originalLowestPositiveCartan n η hη).centralCharacter Λ))
    (hreal : ∀ k, ((originalNativeFullWeightBasis n).repr Λ k).im = 0)
    {ℓ h₁ : ℝ} (hgap : ∀ k, |((originalNativeFullWeightBasis n).repr Λ k).re| ≤ ℓ ∨
      h₁ ≤ |((originalNativeFullWeightBasis n).repr Λ k).re|)
    (i : centralOrdinaryLineIndices (n := n) s) :
    |centralOrdinaryFactorExponent hs hpos η hη hlen hform ν i.val| ≤ ℓ ∨
      h₁ ≤ |centralOrdinaryFactorExponent hs hpos η hη hlen hform ν i.val| := by
  let «λ₀» := (centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν s₀).comp
    (centralNativeFullCartanEquiv s hs).toLinearMap
  let D := originalNativeFullWeightBasis n
  let C₀ := originalLowestPositiveCartan n η hη
  obtain ⟨H, hH, hc, hline⟩ :=
    centralOrdinaryPlaneQuotient_nativeParameter hs hpos η hη hlen hform
      J (Z := Z) (γ := γ) R ν (X := X) q hq
  have he : (PositiveCartan.mk (originalNativeFullCartan n) H hH).centralCharacter «λ₀» =
      C₀.centralCharacter Λ := by
    ext u
    exact smul_left_injective ℂ hv ((hc u v).symm.trans (hΛ u v))
  have hsq := nativeChambers_coordinateSquares_of_character n H C₀.positiveElement
    hH C₀.regular «λ₀» Λ he
  have hspectrum := (coordinateSquares_real_and_absolute D «λ₀» Λ hsq hreal).2
  have hm : |(D.repr «λ₀» (signOrdinaryLineAxis s hs i)).re| ∈ coordinateAbsoluteRealSpectrum D «λ₀» :=
    Multiset.mem_map.mpr ⟨signOrdinaryLineAxis s hs i, by simp, rfl⟩
  rw [hspectrum] at hm
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hm
  rw [← hline i, ← hk]
  exact hgap k

end ClassicalFPP.SectionFour
