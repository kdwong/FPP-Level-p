import ClassicalFPP.ExternalDiscreteSeriesInduction

/-! Vanishing of the fine differential on the split Cartan. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}
  (I : InductionGeometry G O T)

private theorem split_theta (H : G.splitSpace) : G.thetaCartan H.val = -H.val := by
  have h := Module.End.mem_eigenspace_iff.mp H.property
  change G.thetaCartan H.val = (-1 : ℂ) • H.val at h
  simpa only [neg_one_smul] using h

/-- The compact-Cartan nilradical has trivial action of the split center. -/
theorem cartan_radical_split_action_zero (H : G.splitSpace) :
    I.data.cartan.radical.action (I.cartanLift H.val) = 0 := by
  apply LinearMap.ext
  intro v
  apply I.data.cartan.radical_injective
  simp only [LinearMap.zero_apply, map_zero]
  have hc := G.split_central
    (I.data.cartan.radicalEmbedding v) H.val (split_theta (G := G) H)
  have hlift := I.cartanLift_include H.val
  have ha := I.data.cartan.radical_action (I.cartanLift H.val) v
  change I.data.cartan.radicalEmbedding
      (I.data.cartan.radical.action (I.cartanLift H.val) v) =
        (0 : G.levi)
  rw [ha]
  apply Subtype.ext
  change ⁅(((I.cartanLift H.val : I.data.cartan.parabolic) : G.levi) : ℂ ⊗[ℝ] g₀),
    ((I.data.cartan.radicalEmbedding v : G.levi) : ℂ ⊗[ℝ] g₀)⁆ = 0
  rw [hlift]
  exact hc

/-- The compact-Cartan half-sum is zero on every split direction. -/
theorem rhoM_split_zero (H : G.splitSpace) : I.rhoM H.val = 0 := by
  change (1 / 2 : ℂ) • LinearMap.trace ℂ I.data.cartan.radical.V
      (I.data.cartan.radical.action (I.cartanLift H.val)) = 0
  rw [cartan_radical_split_action_zero I H, map_zero, smul_zero]

/-- Under the authorized differential identity of SR--V Proposition 4.2,
the original nilradical half-sum vanishes on the split Cartan. -/
theorem rhoU_split_zero (K : HalfRootData I)
    (h42 : K.Proposition42ForwardStatement) (H : G.splitSpace) :
    G.rhoU H.val = 0 := by
  have h := h42.1 H.val
  rw [K.tau_split_zero H, rhoM_split_zero I H] at h
  simpa only [sub_zero] using h.symm

/-- The fine differential prescribed by SR--V is zero on the split Cartan. -/
theorem fine_parameter_split_zero (K : HalfRootData I)
    (h42 : K.Proposition42ForwardStatement) (H : G.splitSpace) :
    (G.lambda - G.rhoU) H.val = 0 := by
  have htheta := split_theta (G := G) H
  have hcompact : G.compactLift H.val = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change (((G.compactLift H.val : D.h) : P.k) : ℂ ⊗[ℝ] g₀) = 0
    rw [G.compactLift_include]
    simp [htheta]
  rw [LinearMap.sub_apply, rhoU_split_zero I K h42 H]
  change alpha (G.compactLift H.val) - 0 = 0
  rw [hcompact, map_zero]
  ring

end ClassicalFPP.OrdinaryInduction.SRV
