import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenTransfer
import ClassicalFPP.SectionSevenChains
import ClassicalFPP.SectionSixBottomInput

/-! Projection of the half-integral weight and the content grading
on the original Cartan of the real orthogonal Lie algebra. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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

variable {α : Weight a} {β : Weight b}
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hα : Antitone α) (hβ : Antitone β)
  (hdom : C.Dominant (fun _ ↦ True) (spinRows
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β +
    (2 : ℂ) • D.rho))
  (hg : ∀ i, ((signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = contents α β ε δ (.inl i))
  (X : HC.{0} ρP.pair) (μ : CompactType A₀)
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (spinRows
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))

/-- The compact projection and the inclusion of the parabolic of
the content weight into the chosen parabolic, for Theorem 2.3. -/
def spinBottomInput : ABPTV.BottomLayerInput C X := by
  let w := spinRows (basis₀) α β
  let c : Fin a ⊕ Fin b → ℝ := Sum.elim (spinContent α β ε δ) (spinContent β α δ ε)
  have hw : C.compactDominant w :=
    compactDominant_of_real_highest C (μ := w)
      (real_shiftedRows (basis₀) (signature_real_rows P hθ D hD) C
        (fun i ↦ α i) (fun j ↦ β j)) hμ
  have hproj : C.IsLambdaA w (realCoordinateWeightMap (basis₀) c) := by
    refine (lemma61_contents P hθ D Q C hD hε hδ hpos w hα hβ
      (1 / 2) (by norm_num) ?_ ?_ hdom).1
    · intro i
      simp only [w, spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inl, Int.cast_natCast]
    · intro i
      simp only [w, spinRows, shiftedRows, realCoordinateWeightMap_coefficients,
        Sum.elim_inr, Int.cast_natCast]
  exact ⟨μ, w, realCoordinateWeightMap (basis₀) c, hX, hlow, hμ, hw, hproj,
    fun x ↦ (signature_content_root_sign P hθ D Q C hD hε hδ c hg x).mp⟩

include hg in
theorem spin_grading_coordinates :
    ∀ i, ((basis₁) i Q.grading).re = contents α β ε δ i := by
  rintro (i | z)
  · rw [← C.grading_eq]
    exact (congrArg Complex.re (LinearMap.congr_fun (signature_full_dualBasis_restrict_plane
      (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD i) C.compactGrading)).trans (hg i)
  · rw [← C.grading_eq]
    exact congrArg Complex.re (LinearMap.congr_fun (signature_full_dualBasis_restrict_unpaired
      (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD z) C.compactGrading)

end ClassicalFPP.SectionSeven
