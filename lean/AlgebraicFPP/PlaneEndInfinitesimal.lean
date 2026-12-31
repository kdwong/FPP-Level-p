import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndPlacement
import AlgebraicFPP.PlaneEndEvaluation

/-! The covariance and evaluation formulas from the positive root spaces. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd


variable {I : Type} {g : Type} [LieRing g] [LieAlgebra ℂ g] {D : Finset I}
    {H E : g} {K : I → I → g} {i j : I} {M N : I → g} {θ : ℂ}


attribute [local instance 100] LieRing.ofAssociativeRing

variable {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (ρ : g →ₗ⁅ℂ⁆ End ℂ W) (φ : W →ₗ[ℂ] Z) (P : Placement D H E K i j M N)
    {b : ℕ} {x : ℂ}

def lowering (θ : ℂ) (M N : I → g) (a : I) := M a - θ • N a
def actionK (K : I → I → g) (i j : I) := ρ (K i j)

include P

theorem Placement.even_weight (hθ : θ*θ = -1) {a : I} (ha : a ∈ D) :
    ⁅E,lowering θ M N a⁆ = θ • lowering θ M N a := by
  rw [lowering,lie_sub,lie_smul,P.even₁ _ ha,P.even₂ _ ha,smul_neg,sub_neg_eq_add,
    smul_sub,smul_smul,hθ,neg_smul,one_smul,sub_neg_eq_add,add_comm]

theorem Placement.odd_vector {a c t : I} (ha : a ∈ D) (hc : c ∈ D) (hac : a ≠ c)
    (ht : t ∈ D) : ⁅K a c,lowering θ M N t⁆ = rotated (lowering θ M N) a c t := by
  rw [lowering,lie_sub,lie_smul,P.odd₁ _ ha _ hc hac _ ht,P.odd₂ _ ha _ hc hac _ ht]
  simp only [rotated,lowering]
  split_ifs <;> simp [smul_sub] <;> abel

theorem Placement.vector (hθ : θ*θ = -1) :
    Vector D (ρ E) (actionK ρ K) θ (ρ ∘ lowering θ M N) := by
  constructor
  · intro a ha w
    have h := congrArg ρ (P.even_weight hθ ha)
    rw [LieHom.map_lie,map_smul] at h
    exact sub_eq_iff_eq_add'.mp (LinearMap.congr_fun h w)
  · intro a ha c hc hac t ht w
    have h := congrArg ρ (P.odd_vector (θ := θ) ha hc hac ht)
    rw [LieHom.map_lie,show ρ (rotated (lowering θ M N) a c t) =
      rotated (ρ ∘ lowering θ M N) a c t by
        simp only [rotated,Function.comp_apply];split_ifs <;> simp] at h
    exact sub_eq_iff_eq_add'.mp (LinearMap.congr_fun h w)

theorem Placement.evaluation (hθ : θ * θ = -1)
    (ht : ∀ w, φ (ρ H w) = (2*x+2*b) • φ w)
    (hp : ∀ U : g, ∀ z : ℂ, 0 < z.re → ⁅H,U⁆ = z • U → ∀ w, φ (ρ U w) = 0) :
    Evaluation D (ρ E) (actionK ρ K) θ (ρ ∘ lowering θ M N) φ i j b x := by
  constructor
  · intro w
    have h := hp _ 2 (by norm_num) P.pair_pos w
    have ht' := ht w
    rw [P.grade] at ht'
    simp only [Function.comp_apply,lowering,actionK,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_sub,smul_smul,hθ,neg_smul,one_smul,←ht',map_add,
      LinearMap.add_apply] at h ⊢
    have hh := congrArg (fun v : Z ↦ θ • v) h
    simp only [smul_add,smul_sub,smul_zero] at hh
    linear_combination (norm := abel) hh
  · intro a ha hi hj w
    have h1 := hp (M a - K i a) 1 (by norm_num) (by rw [one_smul];exact P.first_pos ha hi hj) w
    have h2 := hp (N a - K j a) 1 (by norm_num) (by rw [one_smul];exact P.second_pos ha hi hj) w
    simp only [map_sub,LinearMap.sub_apply,sub_eq_zero] at h1 h2
    simp only [Function.comp_apply,lowering,actionK,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,h1,h2]

#print axioms Placement.evaluation
#print axioms Placement.vector
end ClassicalFPP.SectionSeven.PlaneEnd
