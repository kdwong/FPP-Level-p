import ClassicalFPP.SectionFourContentTransformStages
import ClassicalFPP.SectionFourContentStagesRadical
import ClassicalFPP.SectionFourNestedCompactDegree
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
import ClassicalFPP.ParabolicRhoTrace

/-! The actual relative nilradical half-trace for a content coarsening. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "R" => (N).relative
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs

private def radicalJoin : (Q₂).u × (R).radical.V →ₗ[ℂ] (Q₁).u where
  toFun v := ⟨(v.1 : g) + ((R).radicalEmbedding v.2 : g), by
    apply (Q₁).u.add_mem
    · exact originalGradedRadical_contentTransform_le n c F hmono hodd v.1.property
    · have hv : ((R).radicalEmbedding v.2 : g) ∈
          (Q₁).u.toSubmodule ⊓ (Q₂).l.toSubmodule := by
        rw [← (N).radical_eq]
        exact ⟨v.2, rfl⟩
      exact hv.1⟩
  map_add' v w := Subtype.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add, AddMemClass.coe_add]; abel)
  map_smul' a v := by
    apply Subtype.ext
    change a • (v.1 : g) + ((R).radicalEmbedding (a • v.2) : g) =
      a • ((v.1 : g) + ((R).radicalEmbedding v.2 : g))
    rw [map_smul, SetLike.val_smul, smul_add]

private theorem radicalJoin_bijective : Function.Bijective (radicalJoin n μ hμ hc F hmono hodd hs) := by
  let J := radicalJoin n μ hμ hc F hmono hodd hs
  have hdis := parabolic_radical_levi_disjoint (Q₂)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro v hv
    have he : (v.1 : g) + ((R).radicalEmbedding v.2 : g) = 0 := congrArg Subtype.val hv
    have hvL : ((R).radicalEmbedding v.2 : g) ∈ (Q₂).l := ((R).radicalEmbedding v.2).property
    have huL : (v.1 : g) ∈ (Q₂).l := by
      have hh : (v.1 : g) = -((R).radicalEmbedding v.2 : g) := eq_neg_of_add_eq_zero_left he
      rw [hh]; exact (Q₂).l.neg_mem hvL
    have hu0 : v.1 = 0 := Subtype.ext (hdis.le_bot ⟨v.1.property, huL⟩)
    have hv0 : v.2 = 0 := by
      apply (R).radical_injective
      apply Subtype.ext
      simpa only [hu0, ZeroMemClass.coe_zero, zero_add, map_zero] using he
    change v = 0
    exact Prod.ext hu0 hv0
  · intro u
    have hu : (u : g) ∈ (Q₂).u.toSubmodule ⊔
        ((Q₁).u.toSubmodule ⊓ (Q₂).l.toSubmodule) := by
      change (u : g) ∈ (originalGradedRadical n (F ∘ c)).toSubmodule ⊔
        ((originalGradedRadical n c).toSubmodule ⊓ (originalGradedLevi n (F ∘ c)).toSubmodule)
      rw [← originalGradedRadical_contentTransform_split n c F hmono hodd]
      exact u.property
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hu
    rw [← (N).radical_eq] at hw
    obtain ⟨r, hr⟩ := hw
    refine ⟨(⟨v, hv⟩, r), ?_⟩
    apply Subtype.ext
    change v + ((R).radicalEmbedding r : g) = (u : g)
    change ((R).radicalEmbedding r : g) = w at hr
    rw [hr]
    exact he

/-- The actual vector-space decomposition of the fine nilradical into
the outer nilradical and the embedded relative nilradical. -/
def contentStagesRadicalSplit : ((Q₂).u × (R).radical.V) ≃ₗ[ℂ] (Q₁).u :=
  LinearEquiv.ofBijective (radicalJoin n μ hμ hc F hmono hodd hs)
    (radicalJoin_bijective n μ hμ hc F hmono hodd hs)

theorem contentStagesRadicalSplit_apply (u : (Q₂).u) (v : (R).radical.V) :
    (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v) : g) =
      (u : g) + ((R).radicalEmbedding v : g) := rfl

theorem contentStages_compact_tangent_parabolic {A₀ B g₀ : Type}
    [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
    {D : CompactWeightData P} (Q : ProperThetaStableParabolic P B)
    (C : BottomLayerCartan D Q) (T : D.h) :
    (Q.parabolicPair.inclusion (C.tangent T) : ℂ ⊗[ℝ] g₀) = ((T : P.k) : ℂ ⊗[ℝ] g₀) :=
  (DFunLike.congr_fun Q.parabolic_inclusion _).trans
    ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq T))

/-- The splitting is equivariant for the original compact Cartan. This
assertion makes no claim about equivariance for the entire fine parabolic. -/
theorem contentStagesRadicalSplit_compact_action (T : originalNativeCompactCartan n)
    (u : (Q₂).u) (v : (R).radical.V) :
    (Q₁).radicalAction ((Q₁).parabolicPair.inclusion ((C₁).tangent T))
      (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v)) =
    contentStagesRadicalSplit n μ hμ hc F hmono hodd hs
      ((Q₂).radicalAction ((Q₂).parabolicPair.inclusion ((C₂).tangent T)) u,
        (R).radical.action ((R).parabolicPair.inclusion ((C₁).tangent T)) v) := by
  have h₁ := contentStages_compact_tangent_parabolic (Q₁) (C₁) T
  have h₂ := contentStages_compact_tangent_parabolic (Q₂) (C₂) T
  have hrH : (((R).parabolic.incl ((R).parabolicPair.inclusion ((C₁).tangent T))) : g) =
      ((T : (originalSymplecticCartanPair n).k) : g) := by
    have he := congrArg (fun x : (Q₂).l ↦ (x : g))
      (DFunLike.congr_fun (R).parabolic_inclusion ((C₁).tangent T))
    have ha := DFunLike.congr_fun
      (contentStagesAmbient_inclusion n c (F ∘ c) (fun i j hij ↦ congrArg F hij)) ((C₁).tangent T)
    exact he.trans (ha.trans ((DFunLike.congr_fun (Q₁).parabolic_inclusion _).symm.trans h₁))
  have hr := congrArg (fun x : (Q₂).l ↦ (x : g))
    ((R).radical_action ((R).parabolicPair.inclusion ((C₁).tangent T)) v)
  change ((R).radicalEmbedding ((R).radical.action _ v) : g) =
    ⁅(((R).parabolicPair.inclusion ((C₁).tangent T) : (R).parabolic) : g),
      ((R).radicalEmbedding v : g)⁆ at hr
  have hr' : ((R).radicalEmbedding ((R).radical.action
        ((R).parabolicPair.inclusion ((C₁).tangent T)) v) : g) =
      ⁅((T : (originalSymplecticCartanPair n).k) : g), ((R).radicalEmbedding v : g)⁆ :=
    hr.trans (congrArg (fun z : g ↦ ⁅z, ((R).radicalEmbedding v : g)⁆) hrH)
  have ho : ((Q₂).radicalAction ((Q₂).parabolicPair.inclusion ((C₂).tangent T)) u : g) =
      ⁅((T : (originalSymplecticCartanPair n).k) : g), (u : g)⁆ :=
    ((Q₂).radical_lie _ u).trans (congrArg (fun z : g ↦ ⁅z, (u : g)⁆) h₂)
  apply Subtype.ext
  change ((Q₁).radicalAction ((Q₁).parabolicPair.inclusion ((C₁).tangent T))
      (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v)) : g) =
    ((Q₂).radicalAction ((Q₂).parabolicPair.inclusion ((C₂).tangent T)) u : g) +
      ((R).radicalEmbedding ((R).radical.action ((R).parabolicPair.inclusion ((C₁).tangent T)) v) : g)
  calc
    _ = ⁅((Q₁).parabolicPair.inclusion ((C₁).tangent T) : g),
        (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v) : g)⁆ := (Q₁).radical_lie _ _
    _ = ⁅((T : (originalSymplecticCartanPair n).k) : g),
        (u : g) + ((R).radicalEmbedding v : g)⁆ :=
      congrArg₂ (fun z w : g ↦ ⁅z, w⁆) h₁
        (contentStagesRadicalSplit_apply n μ hμ hc F hmono hodd hs u v)
    _ = ⁅((T : (originalSymplecticCartanPair n).k) : g), (u : g)⁆ +
        ⁅((T : (originalSymplecticCartanPair n).k) : g), ((R).radicalEmbedding v : g)⁆ := LieRing.lie_add _ _ _
    _ = _ := congrArg₂ (fun z w : g ↦ z + w) ho.symm hr'.symm


end ClassicalFPP.SectionFour
