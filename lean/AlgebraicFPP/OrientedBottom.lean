import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.OrientedProjection
import ClassicalFPP.SectionSevenBottom

/-! The actual input to Theorem 2.3 on the two orthogonal
lattices. The compact projection and the root inequalities are
consequences of the signed content formula. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 490000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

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

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable (s : PlaneSigns a b ε δ)
local notation "e" => s.basis (basis₀)

theorem oriented_root_sign (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (c : Fin a ⊕ Fin b → ℝ) (hg : ∀ i, ((e) i C.compactGrading).re = c i)
    (x : Q.C.h.root) :
    0 ≤ D.weightForm (realCoordinateWeightMap (e) c) (C.root x) ↔
      0 ≤ (x.val Q.grading).re := by
  rw [s.weightMap]
  exact signature_content_root_sign P hθ D Q C hD hε hδ _ (s.grading (basis₀) _ c hg) x

variable {α : Weight a} {β : Weight b}
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hα : Antitone α) (hβ : Antitone β)

def orientedBottomInput (t : ℝ) (ht : 0 ≤ t)
    (w : Dual ℂ D.h) (hw : C.IsRealWeight w)
    (hi : ∀ i, (e).repr w (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (hj : ∀ j, (e).repr w (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (w + (2 : ℂ) • D.rho))
    (hg : ∀ i, ((e) i C.compactGrading).re =
      Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t) i)
    (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ w) : ABPTV.BottomLayerInput C X := by
  let c := Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t)
  have hd := compactDominant_of_real_highest C (μ := w) hw hμ
  have hproj := oriented_lemma61 P hθ D Q C hD s hε hδ hpos w hα hβ t ht hi hj hdom
  exact ⟨μ, w, realCoordinateWeightMap (e) c, hX, hlow, hμ, hd, hproj,
    fun x ↦ (oriented_root_sign P hθ D Q C hD s hε hδ c hg x).mp⟩

def orientedIntegralInput
    (hdom : C.Dominant (fun _ ↦ True) (integralRows (e) α β + (2 : ℂ) • D.rho))
    (hg : ∀ i, ((e) i C.compactGrading).re = integralContents α β ε δ (.inl i))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows (e) α β)) : ABPTV.BottomLayerInput C X := by
  have hr : RealRows (e) := s.real (signature_real_rows P hθ D hD)
  refine orientedBottomInput P hθ D Q C hD s hε hδ hpos hα hβ 0 le_rfl
    (integralRows (e) α β) (hr C (fun i ↦ α i) (fun j ↦ β j)) ?_ ?_ hdom hg X μ hX hlow hμ
  · intro i
    simp only [integralRows, signedRows, realCoordinateWeightMap_coefficients,
      Sum.elim_inl, Int.cast_natCast, add_zero]
  intro i
  simp only [integralRows, signedRows, realCoordinateWeightMap_coefficients,
    Sum.elim_inr, Int.cast_natCast, add_zero]

def orientedSpinInput
    (hdom : C.Dominant (fun _ ↦ True) (spinRows (e) α β + (2 : ℂ) • D.rho))
    (hg : ∀ i, ((e) i C.compactGrading).re = contents α β ε δ (.inl i))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (spinRows (e) α β)) : ABPTV.BottomLayerInput C X := by
  have hr : RealRows (e) := s.real (signature_real_rows P hθ D hD)
  refine orientedBottomInput P hθ D Q C hD s hε hδ hpos hα hβ (1 / 2) (by norm_num)
    (spinRows (e) α β) (real_shiftedRows (e) hr C (fun i ↦ α i) (fun j ↦ β j)) ?_ ?_ hdom hg X μ hX hlow hμ
  · intro i
    simp only [spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
      Sum.elim_inl, Int.cast_natCast]
  intro i
  simp only [spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
    Sum.elim_inr, Int.cast_natCast]

end ClassicalFPP.SectionSix
