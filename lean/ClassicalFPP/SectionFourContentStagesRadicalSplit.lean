import AlgebraicFPP.NestedRadical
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

/-- The actual vector-space decomposition of the fine nilradical into
the outer nilradical and the embedded relative nilradical. -/
def contentStagesRadicalSplit : ((Q₂).u × (R).radical.V) ≃ₗ[ℂ] (Q₁).u :=
  (N).radicalSum (N).radical_inclusion (N).radical_decomposition

theorem contentStagesRadicalSplit_apply (u : (Q₂).u) (v : (R).radical.V) :
    (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v) : g) =
      (u : g) + ((R).radicalEmbedding v : g) :=
  (N).radicalSum_apply (N).radical_inclusion (N).radical_decomposition u v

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
  refine Eq.trans ?_ (contentStagesRadicalSplit_apply n μ hμ hc F hmono hodd hs _ _).symm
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
