import ClassicalFPP.SectionSixOriginalFullRoots
import ClassicalFPP.SectionSixRealCompactCartan

/-! A compact grading for each positive interval, on the original Lie algebra. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (E I F K : Type) [Fintype E] [Fintype I] [Fintype F] [Fintype K]
  [DecidableEq E] [DecidableEq I] [DecidableEq F] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "e" => signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD

/-- The full Cartan grading cuts out all the sites at or above t.
The additional coordinate in odd--odd signature vanishes on the compact Cartan. -/
theorem signature_cut_grading (c : (I ⊕ K) ⊕ E × F → ℝ)
    (hz : ∀ z, c (.inr z) = 0) (t : ℝ) (ht : 0 < t) :
    ∃ H : Q.C.h, (∃ Y : P.kReal, (H : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] (Y : SignatureRealLieAlgebra E I F K)) ∧
      ∀ i, (e) i H = if t ≤ c i then 1 else 0 := by
  let f : I ⊕ K → ℝ := fun i ↦ if t ≤ c (.inl i) then 1 else 0
  let T := (signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm (fun i ↦ (f i : ℂ))
  refine ⟨C.includeCompact T,
    ⟨⟨_, signatureRotation_mem_kReal E I F K P hθ f⟩,
      (C.include_eq T).trans (signature_compact_real_coordinates_ambient E I F K P hθ D hD f)⟩, ?_⟩
  rintro (i | z)
  · rw [← LinearMap.comp_apply,
      signature_full_dualBasis_restrict_plane E I F K P hθ D Q C hD,
      signatureChosenCompactDualBasis_apply]
    change signatureChosenCompactCartanEquiv E I F K P D hθ hD T i = _
    by_cases hi : t ≤ c (.inl i) <;> simp [T, f, hi]
  rw [← LinearMap.comp_apply,
    signature_full_dualBasis_restrict_unpaired E I F K P hθ D Q C hD, hz, if_neg ht.not_ge]
  rfl

end ClassicalFPP.SectionSix
