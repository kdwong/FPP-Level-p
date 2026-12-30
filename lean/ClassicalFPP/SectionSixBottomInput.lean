import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixRootGradingSign
import ClassicalFPP.SectionSixLemma61
import ClassicalFPP.SectionSixFactorTransfer
import ClassicalFPP.SectionSixPositiveChains
import ClassicalFPP.SectionSixRestrictedRootSets

/-! The lowest-type correspondence at the content grading. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option Elab.async false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Module LieAlgebra
private theorem grading_orthogonality {a b ε δ : ℕ}
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (h : Nonempty (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) ∨
      3 ≤ Fintype.card (Fin a ⊕ Fin b))
    (i j : Fin a ⊕ Fin b) (hij : i ≠ j) :
    (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ := by
  rcases h with ⟨z | ⟨u, v⟩⟩ | h
  · exact .inl (by have := z.isLt; omega)
  · right
    have htwo : 2 ≤ Fintype.card (Fin a ⊕ Fin b) :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨i, j, hij⟩
    simp only [Fintype.card_sum, Fintype.card_fin] at htwo
    have he : ε = 1 := by have := u.isLt; omega
    have hd : δ = 1 := by have := v.isLt; omega
    rw [he, hd]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin] at h
    right
    omega

private theorem grading_metric {I E H : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup H] [Module ℂ H]
    (e : Basis I ℂ (Dual ℂ H))
    (B : LinearMap.BilinForm ℝ (Dual ℂ H))
    (hs : B.IsSymm) (hp : ∀ w, w ≠ 0 → 0 < B w w)
    (hd : ∀ i j, B (e i) (e i) = B (e j) (e j))
    (hoff : Nonempty E ∨ 3 ≤ Fintype.card I → ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (T : H) (c : I → ℝ) (hg : ∀ i, (e i T).re = c i)
    (x : Dual ℂ H) (hx : x ∈ compactRowCoordinateRoots E e) :
    0 ≤ B (realCoordinateWeightMap e c) x ↔ 0 ≤ (x T).re := by
  let g : Dual ℂ H →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ (w T).re
      map_add' := fun w w' ↦ by simp
      map_smul' := fun t w ↦ by simp }
  have he : ∀ i, g (e i) = c i := hg
  have h := restricted_root_sign e B hs hp hd hoff g x hx
  rw [realCoordinateWeightMap_sum]
  simp only [he] at h
  exact h

private theorem root_grading_metric {A B g I E : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    [Fintype I] [DecidableEq I] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
    (e : Basis I ℂ (Dual ℂ D.h))
    (hd : ∀ i j, D.weightForm (e i) (e i) = D.weightForm (e j) (e j))
    (hoff : Nonempty E ∨ 3 ≤ Fintype.card I →
      ∀ i j, i ≠ j → D.weightForm (e i) (e j) = 0)
    (hr : Set.range C.root = compactRowCoordinateRoots E e)
    (c : I → ℝ) (hg : ∀ i, (e i C.compactGrading).re = c i) (x : Q.C.h.root) :
    0 ≤ D.weightForm (realCoordinateWeightMap e c) (C.root x) ↔
      0 ≤ (x.val Q.grading).re := by
  rw [← C.grading_eq]
  exact grading_metric e D.weightForm D.symmetric D.positive hd hoff C.compactGrading c hg
    (C.root x) (hr.le (Set.mem_range_self x))

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

/-- The sign of each actual root on the content grading is the
metric sign of its compact restriction against the content weight. -/
theorem signature_content_root_sign (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (c : Fin a ⊕ Fin b → ℝ) (hg : ∀ i, ((basis₀) i C.compactGrading).re = c i)
    (x : Q.C.h.root) :
    0 ≤ D.weightForm (realCoordinateWeightMap (basis₀) c) (C.root x) ↔
      0 ≤ (x.val Q.grading).re := by
  exact root_grading_metric (E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) C (basis₀)
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ)
    (fun h i j hij ↦ signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ
      (grading_orthogonality hε hδ h i j hij) i j hij)
    (signature_original_restricted_root_range P hθ D Q C hD hε hδ) c hg x

set_option maxHeartbeats 2800000

variable {α : Weight a} {β : Weight b}
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hα : Antitone α) (hβ : Antitone β)
  (hdom : C.Dominant (fun _ ↦ True) (integralRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β + (2 : ℂ) • D.rho))
  (hg : ∀ i, ((signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) i C.compactGrading).re = integralContents α β ε δ (.inl i))
  (X : HC.{0} ρP.pair) (μ : CompactType A₀)
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (integralRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))

/-- The dependent input to Theorem 2.3, with the actual compact
projection and the containment of the corresponding parabolic proved. -/
def signatureBottomInput : ABPTV.BottomLayerInput C X := by
  let w := integralRows (basis₀) α β
  let c : Fin a ⊕ Fin b → ℝ := Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0)
  have hw : C.compactDominant w :=
    compactDominant_of_real_highest C (μ := w)
      (signature_real_rows P hθ D hD C (fun i ↦ α i) (fun j ↦ β j)) hμ
  have hproj : C.IsLambdaA w (realCoordinateWeightMap (basis₀) c) := by
    refine (lemma61_contents P hθ D Q C hD hε hδ hpos w hα hβ 0 le_rfl ?_ ?_ hdom).1
    · intro i
      simp only [w, integralRows, signedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inl, Int.cast_natCast, add_zero]
    · intro i
      simp only [w, integralRows, signedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inr, Int.cast_natCast, add_zero]
  exact ⟨μ, w, realCoordinateWeightMap (basis₀) c, hX, hlow, hμ, hw, hproj,
    fun x ↦ (signature_content_root_sign P hθ D Q C hD hε hδ c hg x).mp⟩

include hg in
theorem signature_grading_coordinates :
    ∀ i, ((basis₁) i Q.grading).re = integralContents α β ε δ i := by
  rintro (i | z)
  · rw [← C.grading_eq]
    exact (congrArg Complex.re (LinearMap.congr_fun (signature_full_dualBasis_restrict_plane
      (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD i) C.compactGrading)).trans (hg i)
  · rw [← C.grading_eq]
    exact congrArg Complex.re (LinearMap.congr_fun (signature_full_dualBasis_restrict_unpaired
      (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD z) C.compactGrading)

end ClassicalFPP.SectionSix
