import ClassicalFPP.OrdinaryComparisonGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanKillingProjection

/-! The Killing-orthogonal projection onto the split part of the common Cartan. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}

local notation "g" => ℂ ⊗[ℝ] g₀

namespace CartanGeometry

variable (G : CartanGeometry Q D C alpha)

/-- The anti-invariant part of the common Cartan under the original
Cartan involution. -/
def splitPart : G.cartan →ₗ[ℂ] G.splitSpace where
  toFun H := ⟨(1 / 2 : ℂ) • (H - G.thetaCartan H), by
    apply Module.End.mem_eigenspace_iff.mpr
    change G.thetaCartan ((1 / 2 : ℂ) • (H - G.thetaCartan H)) =
      (-1 : ℂ) • ((1 / 2 : ℂ) • (H - G.thetaCartan H))
    rw [map_smul, map_sub, G.theta_involutive]
    module⟩
  map_add' H K := by
    apply Subtype.ext
    change (1 / 2 : ℂ) • ((H + K) - G.thetaCartan (H + K)) =
      (1 / 2 : ℂ) • (H - G.thetaCartan H) +
        (1 / 2 : ℂ) • (K - G.thetaCartan K)
    rw [map_add]
    module
  map_smul' c H := by
    apply Subtype.ext
    change (1 / 2 : ℂ) • (c • H - G.thetaCartan (c • H)) =
      c • ((1 / 2 : ℂ) • (H - G.thetaCartan H))
    rw [map_smul]
    module

theorem splitPart_apply (H : G.cartan) :
    ((G.splitPart H : G.splitSpace) : G.cartan) =
      (1 / 2 : ℂ) • (H - G.thetaCartan H) := rfl

theorem splitPart_id (Y : G.splitSpace) : G.splitPart Y.val = Y := by
  apply Subtype.ext
  have hY := Module.End.mem_eigenspace_iff.mp Y.property
  change G.thetaCartan Y.val = (-1 : ℂ) • Y.val at hY
  rw [splitPart_apply, hY]
  module

/-- Any projection agreeing with the anti-invariant projection on the
common Cartan is onto the split Cartan space. -/
theorem splitProjection_surjective (p : g →ₗ[ℂ] G.splitSpace)
    (hp : ∀ H : G.cartan, (p H.val).val = G.splitPart H) :
    Function.Surjective p := by
  intro Y
  refine ⟨G.splitInclusion Y, ?_⟩
  apply Subtype.ext
  change (p (Y.val : g)).val = Y.val
  rw [hp Y.val, G.splitPart_id]

theorem compactPart_orthogonal_split (H : G.cartan) (Y : G.splitSpace) :
    killingForm ℂ g
      (((1 / 2 : ℂ) • (H + G.thetaCartan H) : G.cartan) : g)
      (G.splitInclusion Y) = 0 := by
  let θ := complexificationLieEquiv P.theta
  have hθH : θ (H : g) = (G.thetaCartan H : g) := (G.theta_include H).symm
  have hθθH : θ (G.thetaCartan H : g) = (H : g) := by
    rw [← G.theta_include, G.theta_involutive]
  have hθY : θ (G.splitInclusion Y) = -G.splitInclusion Y := by
    have hY := Module.End.mem_eigenspace_iff.mp Y.property
    change G.thetaCartan Y.val = (-1 : ℂ) • Y.val at hY
    change θ (Y.val : g) = -(Y.val : g)
    rw [← G.theta_include, hY]
    simp
  let K : G.cartan := (1 / 2 : ℂ) • (H + G.thetaCartan H)
  have hθK : θ (K : g) = (K : g) := by
    change θ ((1 / 2 : ℂ) • ((H : g) + (G.thetaCartan H : g))) =
      (1 / 2 : ℂ) • ((H : g) + (G.thetaCartan H : g))
    rw [map_smul, map_add, hθH, hθθH]
    abel_nf
  have hB := LieAlgebra.killingForm_of_equiv_apply θ (K : g) (G.splitInclusion Y)
  rw [hθK, hθY] at hB
  have hneg : killingForm ℂ g (K : g) (-G.splitInclusion Y) =
      -killingForm ℂ g (K : g) (G.splitInclusion Y) := map_neg _ _
  rw [hneg] at hB
  have hz : killingForm ℂ g (K : g) (G.splitInclusion Y) = 0 := by
    have htwo : (2 : ℂ) * killingForm ℂ g (K : g) (G.splitInclusion Y) = 0 := by
      linear_combination -hB
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact hz

/-- The ambient Killing form determines a projection onto the split
Cartan space. On the common Cartan, this projection is the anti-invariant
part under the original involution. -/
theorem exists_splitProjection :
    ∃ p : g →ₗ[ℂ] G.splitSpace,
      (∀ H : G.cartan, (p H.val).val = G.splitPart H) ∧
      (∀ X : g, ∀ Y : G.splitSpace,
        killingForm ℂ g X (G.splitInclusion Y) =
          killingForm ℂ g (G.splitInclusion (p X)) (G.splitInclusion Y)) := by
  obtain ⟨π, hπ, _, _, hB⟩ :=
    exists_killingForm_cartan_projection G.cartan G.splitGrading
  let p : g →ₗ[ℂ] G.splitSpace := G.splitPart.comp π
  refine ⟨p, ?_, ?_⟩
  · intro H
    change ((G.splitPart (π H.val) : G.splitSpace) : G.cartan) = G.splitPart H
    rw [hπ]
  · intro X Y
    have hBY := hB Y.val X
    change killingForm ℂ g (Y.val : g) (π X : g) =
      killingForm ℂ g (Y.val : g) X at hBY
    change killingForm ℂ g X (Y.val : g) =
      killingForm ℂ g ((G.splitPart (π X) : G.splitSpace).val.val) (Y.val : g)
    rw [LieModule.traceForm_comm ℂ g g X (Y.val : g), ← hBY,
      LieModule.traceForm_comm ℂ g g (Y.val : g) (π X : g)]
    have hdecomp : (π X : G.cartan) =
        G.splitPart (π X) + (1 / 2 : ℂ) • (π X + G.thetaCartan (π X)) := by
      rw [splitPart_apply]
      module
    conv_lhs =>
      rw [hdecomp]
    change killingForm ℂ g
        (G.splitInclusion (G.splitPart (π X)) +
          (((1 / 2 : ℂ) • (π X + G.thetaCartan (π X)) : G.cartan) : g))
        (G.splitInclusion Y) = _
    rw [map_add, LinearMap.add_apply]
    rw [G.compactPart_orthogonal_split (π X) Y, add_zero]
    rfl

end CartanGeometry
end ClassicalFPP.OrdinaryInduction.SRV
