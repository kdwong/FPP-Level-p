import ClassicalFPP.OriginalCompactQuotientHighestWeight
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Subalgebra

variable {L K : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRing K] [LieAlgebra ℂ K] [FiniteDimensional ℂ K]
  (h : LieSubalgebra ℂ K) [LieRing.IsNilpotent h] (H : h)
  (ι : L →ₗ⁅ℂ⁆ K) (hi : Function.Injective ι) (hh : h ≤ ι.range)

include hi hh

/-- A subalgebra containing the Cartan inherits the actual negative and
nonnegative triangular sum by inverse image. -/
theorem rootTriangular_comap_sup_eq_top :
    ((positiveRootSubalgebra h (-H)).comap ι).toSubmodule ⊔
      ((nonnegativeRootSubalgebra h H).comap ι).toSubmodule = ⊤ := by
  let r := ι.toLinearMap.leftInverse
  have hr (x : L) : r (ι x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) x
  let U : LieSubmodule ℂ h K :=
    { ι.range.toSubmodule with lie_mem := fun {T _} hx ↦ ι.range.lie_mem (hh T.property) hx }
  let S := ((positiveRootSubalgebra h (-H)).comap ι).toSubmodule ⊔
    ((nonnegativeRootSubalgebra h H).comap ι).toSubmodule
  have hs : U.toSubmodule ≤ S.comap r := by
    rw [LieModule.eq_iSup_inf_genWeightSpace ℂ h K U, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a x hx ↦ ?_
    obtain ⟨y, rfl⟩ := hx.1
    change r (ι y) ∈ S
    rw [hr]
    by_cases ha : (a H).re < 0
    · apply Submodule.mem_sup_left
      apply LieSubmodule.mem_iSup_of_mem (a : Module.Dual ℂ h)
      apply LieSubmodule.mem_iSup_of_mem
        (show 0 < ((a : Module.Dual ℂ h) (-H)).re by
          simpa only [map_neg, Complex.neg_re, LieModule.Weight.toLinear_apply] using neg_pos.mpr ha)
      exact hx.2
    · apply Submodule.mem_sup_right
      exact LieSubmodule.mem_iSup_of_mem (a : Module.Dual ℂ h)
        (LieSubmodule.mem_iSup_of_mem (le_of_not_gt ha) hx.2)
  apply top_unique
  intro x _
  have hx := hs (show ι x ∈ U from ⟨x, rfl⟩)
  change r (ι x) ∈ S at hx
  exact hr x ▸ hx

/-- When the original root spaces are ordinary weight spaces, the actual
negative inverse-image algebra is spanned by strictly negative grading
eigenvectors of the subgroup Lie algebra. -/
theorem negativeRoot_comap_le_eigenspaces
    (hroot : ∀ (a : Module.Dual ℂ h) {x : K}, x ∈ rootSpace h (a : h → ℂ) →
      ⁅(H : K), x⁆ = a H • x)
    (H₀ : L) (hH : ι H₀ = (H : K)) :
    ((positiveRootSubalgebra h (-H)).comap ι).toSubmodule ≤
      ⨆ a : {a : Module.Dual ℂ h // 0 < (a H).re},
        (LieAlgebra.ad ℂ L H₀).eigenspace (-a.1 H) := by
  let r := ι.toLinearMap.leftInverse
  have hr (x : L) : r (ι x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) x
  let U : LieSubmodule ℂ h K :=
    { ι.range.toSubmodule with lie_mem := fun {T _} hx ↦ ι.range.lie_mem (hh T.property) hx }
  let N := U ⊓ ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ)
  let S := ⨆ a : {a : Module.Dual ℂ h // 0 < (a H).re},
    (LieAlgebra.ad ℂ L H₀).eigenspace (-a.1 H)
  have hs : N.toSubmodule ≤ S.comap r := by
    rw [LieModule.eq_iSup_inf_genWeightSpace ℂ h K N, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a x hx ↦ ?_
    by_cases ha : (a H).re < 0
    · let b : {a : Module.Dual ℂ h // 0 < (a H).re} :=
        ⟨-(a : Module.Dual ℂ h), by
          simpa only [LinearMap.neg_apply, Complex.neg_re, LieModule.Weight.toLinear_apply]
            using neg_pos.mpr ha⟩
      apply Submodule.mem_iSup_of_mem b
      apply Module.End.mem_eigenspace_iff.mpr
      obtain ⟨y, hy⟩ := hx.1.1
      have hyι : ι y = x := hy
      have hry : r x = y := (congrArg r hy).symm.trans (hr y)
      change ⁅H₀, r x⁆ = (-b.1 H) • r x
      rw [hry]
      apply hi
      calc
        ι ⁅H₀, y⁆ = ⁅ι H₀, ι y⁆ := ι.map_lie H₀ y
        _ = ⁅(H : K), x⁆ := congrArg₂ (fun X Y : K ↦ ⁅X, Y⁆) hH hy
        _ = a H • x := hroot (a : Module.Dual ℂ h) hx.2
        _ = ι ((-b.1 H) • y) := by
          have hb : -b.1 H = a H := by
            simp only [b, LinearMap.neg_apply, neg_neg, LieModule.Weight.toLinear_apply]
          exact ((ι.map_smul (-b.1 H) y).trans
            (congrArg₂ (fun c : ℂ ↦ fun t : K ↦ c • t) hb hyι)).symm
    · have hp : x ∈ nonnegativeRootSubalgebra h H :=
        LieSubmodule.mem_iSup_of_mem (a : Module.Dual ℂ h)
          (LieSubmodule.mem_iSup_of_mem (le_of_not_gt ha) hx.2)
      have hx0 : x = 0 := by
        apply (Submodule.mem_bot ℂ).mp
        rw [← (isCompl_positive_nonpositive_rootSubalgebra h (-H)).disjoint.eq_bot]
        refine ⟨hx.1.2, ?_⟩
        change x ∈ nonnegativeRootSubalgebra h (- -H)
        simpa only [neg_neg] using hp
      change r x ∈ S
      rw [hx0, map_zero]
      exact S.zero_mem
  intro x hx
  have hm : ι x ∈ N := ⟨⟨x, rfl⟩, hx⟩
  have hx' := hs hm
  change r (ι x) ∈ S at hx'
  exact hr x ▸ hx'

end Subalgebra

namespace BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

include C

/-- Every original compact Cartan element acts semisimply on the original
compact Lie algebra, by restriction from the given full Cartan. -/
theorem compactCartan_ad_isSemisimple (H : D.h) :
    (LieAlgebra.ad ℂ P.k (H : P.k)).IsSemisimple := by
  have hH : (((H : P.k) : ℂ ⊗[ℝ] g₀)) ∈ Q.C.h :=
    C.include_eq H ▸ (C.includeCompact H).property
  have hs := IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := Q.C.h) hH
  have hk : P.k.toSubmodule ∈
      (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) ((H : P.k) : ℂ ⊗[ℝ] g₀)).invtSubmodule := by
    intro x hx
    exact P.k.lie_mem H.val.property hx
  exact hs.restrict hk

/-- The original compact root spaces are ordinary adjoint weight spaces. -/
theorem compactRootSpace_lie_eq_smul (a : Module.Dual ℂ D.h)
    {x : P.k} (hx : x ∈ rootSpace D.h (a : D.h → ℂ)) (H : D.h) :
    ⁅(H : P.k), x⁆ = a H • x := by
  have he : x ∈ (LieAlgebra.ad ℂ P.k (H : P.k)).maxGenEigenspace (a H) :=
    (LieModule.genWeightSpace_le_genWeightSpaceOf P.k H a) hx
  rw [(C.compactCartan_ad_isSemisimple H).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at he
  exact Module.End.mem_eigenspace_iff.mp he

end BottomLayerCartan
end ClassicalFPP
