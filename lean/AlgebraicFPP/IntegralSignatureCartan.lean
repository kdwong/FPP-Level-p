import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralCartan

/-! The integral Cartan identities on the original orthogonal
signature algebra, for any pair of signs at the two ends. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD


variable (s : PlaneSigns a b ε δ)

local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)

/-- The standard basis, with either permitted orientation of
each row, satisfies the hypotheses of the integral argument. -/
theorem integral_cartan (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β) :
    IntegralCartan C (e₀) (e₁) α β := by
  refine ⟨s.real (signature_real_rows P hθ D hD),
    signed_integralVectorRule P hθ D hD s hε hδ hpos C.ambientPoints C.ambientConnected,
    oriented_full_roots P hθ D Q C hD s hε hδ,?_,?_,
    oriented_cut P hθ D Q C hD s (integralContents α β ε δ) (fun _ ↦ rfl),
    signature_stableCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD,?_⟩
  · intro hdom
    refine oriented_lemma61 P hθ D Q C hD s hε hδ hpos
      (integralRows (e₀) α β) hα hβ 0 le_rfl ?_ ?_ hdom
    · intro i
      simp only [integralRows,signedRows,realCoordinateWeightMap_coefficients,
        Sum.elim_inl,Int.cast_natCast,add_zero]
    intro i
    simp only [integralRows,signedRows,realCoordinateWeightMap_coefficients,
      Sum.elim_inr,Int.cast_natCast,add_zero]
  · intro hg x
    refine (oriented_root_sign P hθ D Q C hD s hε hδ
      (Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0)) ?_ x).mp
    intro i
    have hi := hg (.inl i)
    rw [← C.grading_eq] at hi
    exact (congrArg Complex.re (s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading)).symm.trans hi
  intro he hd x hx
  obtain ⟨i,hi⟩ := signature_theta_zero hθ C hD he hd x hx
  exact ⟨i,s.full_zero (basis₁) hi⟩

end ClassicalFPP.SectionSix
