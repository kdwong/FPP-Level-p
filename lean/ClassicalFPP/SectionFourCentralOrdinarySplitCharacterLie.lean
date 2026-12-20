import ClassicalFPP.SectionFourCentralOrdinarySplitProjection
import ClassicalFPP.SectionFourCentralOrdinaryRadicalIdentification

/-! The infinitesimal split characters of the actual ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Positive root vectors are Killing orthogonal to the common Cartan. -/
theorem centralOriginalOrdinaryRadical_killing_cartant_zero
    (H : (G).cartan) (X : U) :
    killingForm ℂ g H.val X.val = 0 := by
  have hH : (H : g) ∈ rootSpace (G).cartan (0 : (G).cartan → ℂ) := by
    rw [rootSpace_zero_eq]
    exact H.property
  have hle : (positiveRootSubalgebra (G).cartan (G).splitGrading).toSubmodule ≤
      LinearMap.ker (killingForm ℂ g (H : g)) := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    apply iSup_le
    intro α
    apply iSup_le
    intro hα Y hY
    change killingForm ℂ g (H : g) Y = 0
    apply killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
      ℂ g (G).cartan hH hY
    intro he
    have hz := congrFun he (G).splitGrading
    change 0 + α (G).splitGrading = (0 : ℂ) at hz
    rw [zero_add] at hz
    simp [hz] at hα
  exact hle X.property

/-- The actual split projection kills the positive root nilradical. -/
theorem centralOriginalOrdinarySplitProjection_radical_zero (X : U) :
    centralOriginalSplitProjection s hs hpos μ hμ hlen hform X.val = 0 := by
  apply centralOriginalSplitProjection_eq_zero_of_killing
    s hs hpos μ hμ hlen hform
  intro Y
  rw [LieModule.traceForm_comm ℂ g g]
  exact centralOriginalOrdinaryRadical_killing_cartant_zero
    s hs hpos μ hμ hlen hform Y.val X

/-- The split projection vanishes on brackets in the ordinary Levi. -/
theorem centralOriginalOrdinarySplitProjection_levi_bracket_zero
    (X Z : (G).levi) :
    centralOriginalSplitProjection s hs hpos μ hμ hlen hform (⁅X, Z⁆ : g) = 0 := by
  apply centralOriginalSplitProjection_eq_zero_of_killing
    s hs hpos μ hμ hlen hform
  intro Y
  have hθY : complexificationLieEquiv (originalSymplecticCartanPair n).theta
      Y.val.val = -Y.val.val := by
    have hY := Module.End.mem_eigenspace_iff.mp Y.property
    change (G).thetaCartan Y.val = (-1 : ℂ) • Y.val at hY
    rw [← (G).theta_include, hY]
    simp
  have hspan : Y.val.val ∈ centralComplexSplitSpan s hs :=
    centralCommonCartan_theta_neg_mem_splitSpan s hs Y.val hθY
  have hcentral' : ⁅Y.val.val, Z.val⁆ = 0 :=
    centralComplexSplitSpan_central_in_ordinaryLevi
      s hs ⟨Y.val.val, hspan⟩ Z
  have hcentral : ⁅Z.val, Y.val.val⁆ = 0 := by
    rw [← lie_skew, hcentral', neg_zero]
  change killingForm ℂ g ⁅X.val, Z.val⁆ Y.val.val = 0
  rw [LieModule.traceForm_apply_lie_apply ℂ g g X.val Z.val Y.val.val,
    hcentral, map_zero]

/-- The projection on the actual parabolic factors through its Levi retraction. -/
theorem centralOriginalOrdinarySplitProjection_eq_levi (X : S) :
    centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform X =
      centralOriginalSplitProjection s hs hpos μ hμ hlen hform
        (centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform X).val := by
  let L := centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform X
  let J := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  have hker : centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
      (X - J L) = 0 := by
    rw [map_sub]
    have hj := centralOriginalOrdinaryLeviProjection_retraction
      s hs hpos μ hμ hlen hform L
    change centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
      (J L) = L at hj
    rw [hj]
    exact sub_self _
  have hrad : (X - J L).val ∈ U :=
    (centralOriginalOrdinaryLeviProjection_kernel
      s hs hpos μ hμ hlen hform (X - J L)).mp hker
  have hz := centralOriginalOrdinarySplitProjection_radical_zero
    s hs hpos μ hμ hlen hform ⟨(X - J L).val, hrad⟩
  change centralOriginalSplitProjection s hs hpos μ hμ hlen hform
    (X.val - L.val) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Every functional on the split Cartan gives a Lie character of the
actual ordinary parabolic at the infinitesimal level. -/
theorem centralOriginalOrdinarySplitProjection_bracket_zero (X Z : S) :
    centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform ⁅X, Z⁆ = 0 := by
  rw [centralOriginalOrdinarySplitProjection_eq_levi]
  rw [centralOriginalOrdinaryLeviProjection_lie]
  exact centralOriginalOrdinarySplitProjection_levi_bracket_zero
    s hs hpos μ hμ hlen hform _ _

/-- The infinitesimal character with prescribed continuous parameter on
the actual central ordinary parabolic. -/
def centralOriginalOrdinarySplitDifferential
    (ν : Module.Dual ℂ (G).splitSpace) : S →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := ν.comp
    (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform)
  map_lie' := by
    intro X Z
    change ν (centralOriginalOrdinarySplitProjection
      s hs hpos μ hμ hlen hform ⁅X, Z⁆) = ⁅ν _, ν _⁆
    rw [centralOriginalOrdinarySplitProjection_bracket_zero]
    simp only [map_zero, Ring.lie_def, mul_comm, sub_self]

/-- The prescribed infinitesimal character vanishes on every compact
tangent vector, including those of disconnected compact components. -/
theorem centralOriginalOrdinarySplitDifferential_compact_zero
    (ν : Module.Dual ℂ (G).splitSpace)
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    centralOriginalOrdinarySplitDifferential
      s hs hpos μ hμ hlen hform ν ((centralOriginalOrdinaryParabolicPair
        s hs hpos μ hμ hlen hform).inclusion D) = 0 := by
  change ν (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform
    ((centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).inclusion D)) = 0
  rw [centralOriginalOrdinarySplitProjection_compact_zero, map_zero]

end ClassicalFPP.SectionFour
