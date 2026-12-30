import ClassicalFPP.SectionTenSimpleRoots
import ClassicalFPP.SectionTenProductCoroots
import ClassicalFPP.RationalFirstLevel

/-! Restriction of a dominant real infinitesimal character to the factors. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


local notation "G" => positive E C D

/-- Projection to the two Cartans preserves the real root spans. -/
theorem real_components (x : (G).rootSystem.rootSpan ℝ) :
    ((join E C D).symm x.val).1 ∈ C.rootSystem.rootSpan ℝ ∧
    ((join E C D).symm x.val).2 ∈ D.rootSystem.rootSpan ℝ := by
  obtain ⟨x,hx⟩ := x
  change ((join E C D).symm x).1 ∈ C.rootSystem.rootSpan ℝ ∧
    ((join E C D).symm x).2 ∈ D.rootSystem.rootSpan ℝ
  change x ∈ Submodule.span ℝ (Set.range (fun γ : (cartan E C D).root ↦ γ.val.toLinear)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨γ,rfl⟩ := hy
    change ((join E C D).symm γ.val.toLinear).1 ∈ C.rootSystem.rootSpan ℝ ∧
      ((join E C D).symm γ.val.toLinear).2 ∈ D.rootSystem.rootSpan ℝ
    rcases alternatives E C D γ with ⟨α,rfl⟩|⟨β,rfl⟩
    · rw [left_linear,LinearEquiv.symm_apply_apply]
      exact ⟨(C.rootSystem.rootSpanMem ℝ α).property,Submodule.zero_mem _⟩
    rw [right_linear,LinearEquiv.symm_apply_apply]
    exact ⟨Submodule.zero_mem _,(D.rootSystem.rootSpanMem ℝ β).property⟩
  | zero => rw [map_zero]; exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2 hy.2⟩
  | smul t x _ hx =>
    rw [show (join E C D).symm (t • x) = t • (join E C D).symm x from
      ((join E C D).symm.restrictScalars ℝ).map_smul t x]
    exact ⟨Submodule.smul_mem _ t hx.1,Submodule.smul_mem _ t hx.2⟩

def firstWeight (x : (G).rootSystem.rootSpan ℝ) : C.rootSystem.rootSpan ℝ :=
  ⟨_,(real_components E C D x).1⟩

def secondWeight (x : (G).rootSystem.rootSpan ℝ) : D.rootSystem.rootSpan ℝ :=
  ⟨_,(real_components E C D x).2⟩

theorem join_weights (x : (G).rootSystem.rootSpan ℝ) :
    join E C D ((firstWeight E C D x).val,(secondWeight E C D x).val) = x.val :=
  (join E C D).apply_symm_apply _

private theorem on_coroot {U : Type*} [LieRing U] [LieAlgebra ℂ U] [FiniteDimensional ℂ U]
    [IsKilling ℂ U] (B : PositiveCartan U) (x : B.rootSystem.rootSpan ℝ) (α : B.h.root) :
    (B.realRootSystem.coroot' α x : ℂ) = x.val (B.rootSystem.coroot α) := by
  let _ := RootPairing.IsValuedIn.trans B.rootSystem ℝ ℤ
  exact B.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ x (B.realRootSystem.coroot α)

theorem first_pair (x : (G).rootSystem.rootSpan ℝ) (α : C.h.root) :
    (G).realRootSystem.coroot' (left E C D α) x =
      C.realRootSystem.coroot' α (firstWeight E C D x) := by
  apply Complex.ofReal_injective
  rw [on_coroot,on_coroot,← join_weights E C D x]
  refine (join_apply E C D (firstWeight E C D x).val (secondWeight E C D x).val
    ((G).rootSystem.coroot (left E C D α))).trans ?_
  rw [left_coroot,map_zero,add_zero]

theorem second_pair (x : (G).rootSystem.rootSpan ℝ) (β : D.h.root) :
    (G).realRootSystem.coroot' (right E C D β) x =
      D.realRootSystem.coroot' β (secondWeight E C D x) := by
  apply Complex.ofReal_injective
  rw [on_coroot,on_coroot,← join_weights E C D x]
  refine (join_apply E C D (firstWeight E C D x).val (secondWeight E C D x).val
    ((G).rootSystem.coroot (right E C D β))).trans ?_
  rw [right_coroot,map_zero,zero_add]

def firstParameter (Λ : (G).DominantRealParameter) : C.DominantRealParameter :=
  ⟨firstWeight E C D Λ.val, fun α hα ↦ by
    rw [← first_pair]
    exact Λ.property _ ((left_simple E C D α).mpr hα)⟩

def secondParameter (Λ : (G).DominantRealParameter) : D.DominantRealParameter :=
  ⟨secondWeight E C D Λ.val, fun β hβ ↦ by
    rw [← second_pair]
    exact Λ.property _ ((right_simple E C D β).mpr hβ)⟩

/-- A dominant real parameter for a product violates the fundamental
parallelepiped bound precisely when one of its two restrictions does. -/
theorem outside_iff (Λ : (G).DominantRealParameter) :
    Λ.OutsideFPP ↔ (firstParameter E C D Λ).OutsideFPP ∨
                   (secondParameter E C D Λ).OutsideFPP := by
  constructor
  · rintro ⟨γ,hγ,h⟩
    rcases alternatives E C D γ with ⟨α,rfl⟩|⟨β,rfl⟩
    · exact .inl ⟨α,(left_simple E C D α).mp hγ, h.trans_eq (first_pair E C D Λ.val α)⟩
    exact .inr ⟨β,(right_simple E C D β).mp hγ,h.trans_eq (second_pair E C D Λ.val β)⟩
  rintro (⟨α,hα,h⟩|⟨β,hβ,h⟩)
  · exact ⟨_,(left_simple E C D α).mpr hα,h.trans_eq (first_pair E C D Λ.val α).symm⟩
  exact ⟨_,(right_simple E C D β).mpr hβ,h.trans_eq (second_pair E C D Λ.val β).symm⟩

end ClassicalFPP.SectionTen.ProductSystem
