import ClassicalFPP.OrdinaryInnerRadical
import ClassicalFPP.SectionFourPositiveRootTrace
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.ParabolicLeviReductive

/-! The modular half-density on the common Cartan of the inner induction. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B O T g₀ : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {alpha : Module.Dual ℂ D.h}

local notation "g" => ℂ ⊗[ℝ] g₀

/-- The content grading, considered as an element of the common Cartan. -/
def CartanGeometry.fineGrading (G : CartanGeometry Q D C alpha) : G.cartan :=
  ⟨Q.grading.val, by
    rw [G.cartan_eq]
    refine ⟨Q.cartan_le_levi Q.grading.property, ?_⟩
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] G.realSplit, Q.grading.val⁆ = 0
    rw [← lie_skew, Q.grading_centralizes_levi ⟨_, G.split_in_levi⟩, neg_zero]⟩

namespace InductionGeometry

variable [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
    {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "h" => G.cartan
local notation "Y" => J.ordinaryGrading
local notation "N" => J.data.inner.parabolicData
local notation "uPlus" => positiveRootSubalgebra h Y
local notation "Rα" => fun β : (h).root ↦ (rootSpace h (β.1 : h → ℂ)).toSubmodule

/-- The positive roots of the actual inner radical, indexed by ambient
roots of the common Cartan. -/
def innerRadicalRoots : Finset (h).root :=
  Finset.univ.filter fun β : (h).root ↦ 0 < (β.1 Y).re ∧ β.1 G.fineGrading = 0

private theorem weight_positive_of_mem {χ : Weight ℂ h g} {x : g} (hx : x ≠ 0)
    (hχ : x ∈ rootSpace h χ) (hp : x ∈ uPlus) : 0 < (χ Y).re := by
  by_contra hn
  let f := fun α : Module.Dual ℂ h ↦ rootSpace h (α : h → ℂ)
  let S : Set (Module.Dual ℂ h) := {α | 0 < (α Y).re}
  have hi : iSupIndep f := (iSupIndep_genWeightSpace (M := g) (L := h) (R := ℂ)).comp
    (fun α β he ↦ DFunLike.coe_injective he)
  have hd := LieSubmodule.disjoint_toSubmodule.mpr
    (hi.disjoint_biSup (x := χ.toLinear) (y := S) (show χ.toLinear ∉ S from hn))
  exact hx (Submodule.disjoint_def.mp hd x hχ hp)

/-- The embedded radical is the sum of the strictly positive root spaces
of the common Cartan that belong to the content Levi. -/
theorem innerRadicalEmbedding_eq_rootSum :
    LinearMap.range (Q.l.incl.toLinearMap.comp (N).radicalEmbedding) =
      ⨆ β ∈ J.innerRadicalRoots, Rα β := by
  rw [J.innerRadicalEmbedding_ambient_range]
  let W : LieSubmodule ℂ h g :=
    { (uPlus).toSubmodule ⊓ Q.l.toSubmodule with
      lie_mem := by
        intro H x hx
        refine ⟨?_, Q.l.lie_mem (G.cartan_le_levi H.property) hx.2⟩
        exact (⨆ χ : Module.Dual ℂ h, ⨆ (_ : 0 < (χ Y).re),
          rootSpace h (χ : h → ℂ)).lie_mem hx.1 }
  change W.toSubmodule = _
  apply le_antisymm
  · rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace («N» := W)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ x hx ↦ ?_
    by_cases hx0 : x = 0
    · exact hx0.symm ▸ Submodule.zero_mem _
    have hp := J.weight_positive_of_mem hx0 hx.2 hx.1.1
    have hn : χ.IsNonZero := by
      intro hz
      have he : χ Y = 0 := congrFun hz Y
      rw [he, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    let β : (h).root := ⟨χ, by simpa [LieSubalgebra.root] using hn⟩
    have hg : β.1 G.fineGrading = 0 :=
      (smul_eq_zero.mp ((IsKilling.lie_eq_smul_of_mem_rootSpace hx.2 G.fineGrading).symm.trans
        (Q.grading_centralizes_levi ⟨x, hx.1.2⟩))).resolve_right hx0
    have hβ : β ∈ J.innerRadicalRoots :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hg⟩
    apply Submodule.mem_iSup_of_mem β
    have hx' : x ∈ Rα β := hx.2
    exact Submodule.mem_iSup_of_mem hβ hx'
  · refine iSup₂_le fun β hβ x hx ↦ ?_
    obtain ⟨hp, hg⟩ := (Finset.mem_filter.mp hβ).2
    refine ⟨(rootSpace_le_positiveRootSubalgebra_iff h Y β).mpr hp hx, ?_⟩
    apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    change ⁅G.fineGrading.val, x⁆ = 0
    have he : ⁅G.fineGrading.val, x⁆ = β.1 G.fineGrading • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace
        (show x ∈ rootSpace h (β.1 : h → ℂ) from hx) G.fineGrading
    rw [he, hg, zero_smul]

/-- The inner modular half-density is exactly the positive half-sum in
the content Levi, with positivity determined by the chosen ordinary
parabolic. -/
theorem inner_halfDensity_cartan (H : h) :
    J.data.inner.halfDensity.differential (J.innerCartanLift H) =
      (1 / 2 : ℂ) * ∑ β ∈ J.innerRadicalRoots, β.1 H := by
  let i := Q.l.incl.toLinearMap.comp (N).radicalEmbedding
  let V := LinearMap.range i
  let e : (N).radical.V ≃ₗ[ℂ] V :=
    LinearEquiv.ofInjective i (Subtype.val_injective.comp (N).radical_injective)
  let X := J.innerCartanLift H
  let A := e.conj ((N).radical.action X)
  have he (v : (N).radical.V) : (e v : g) = i v := rfl
  have hA (v : V) : (A v : g) = ⁅H.val, v.val⁆ := by
    change i ((N).radical.action X (e.symm v)) = _
    have hv := congrArg (fun z : Q.l ↦ z.val) ((N).radical_action X (e.symm v))
    change i ((N).radical.action X (e.symm v)) = ⁅X.val.val, i (e.symm v)⁆ at hv
    have hev : i (e.symm v) = v.val := (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply v))
    rw [J.innerCartanLift_include H, hev] at hv
    exact hv
  rw [J.data.inner.halfTrace, ← LinearMap.trace_conj' ((N).radical.action X) e]
  exact congrArg ((1 / 2 : ℂ) * ·)
    (rootSum_trace_eq_sum h J.innerRadicalRoots V J.innerRadicalEmbedding_eq_rootSum H A hA)

end InductionGeometry
end ClassicalFPP.OrdinaryInduction.SRV
