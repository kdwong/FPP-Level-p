import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneOppositeEvaluation
import ClassicalFPP.CoinducedSections
import ClassicalFPP.SectionThreeTransition

/-! The transition on compact sections follows from the two computed
inducing evaluations and the normalized intertwining identity. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

section TensorAction

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

def planeTensorSectionAction (Γ : symmetricTracefree →ₗ[ℂ] Module.End ℂ V)
    (T₀ : W →ₗ[ℂ] V) : symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] V :=
  TensorProduct.lift
    { toFun := fun Y ↦ (Γ Y).comp T₀
      map_add' := by intros; ext w; simp
      map_smul' := by intros; ext w; simp }

@[simp] theorem planeTensorSectionAction_tmul
    (Γ : symmetricTracefree →ₗ[ℂ] Module.End ℂ V) (T₀ : W →ₗ[ℂ] V)
    (Y : symmetricTracefree) (w : W) :
    planeTensorSectionAction Γ T₀ (Y ⊗ₜ[ℂ] w) = Γ Y (T₀ w) := rfl

/-- Intertwining the two actions and fixing the lowest-type map gives
the projected intertwining identity on every subspace of the tensor product. -/
theorem plane_normalized_action_intertwines
    (Γplus Γminus : symmetricTracefree →ₗ[ℂ] Module.End ℂ V)
    (A : V →ₗ[ℂ] V) (T₀ : W →ₗ[ℂ] V)
    (hA : ∀ Y, A.comp (Γplus Y) = (Γminus Y).comp A)
    (hT₀ : A.comp T₀ = T₀) :
    A.comp (planeTensorSectionAction Γplus T₀) = planeTensorSectionAction Γminus T₀ := by
  apply TensorProduct.ext'
  intro Y w
  change A (Γplus Y (T₀ w)) = Γminus Y (T₀ w)
  have he := LinearMap.congr_fun (hA Y) (T₀ w)
  change A (Γplus Y (T₀ w)) = Γminus Y (A (T₀ w)) at he
  rw [show A (T₀ w) = T₀ w from LinearMap.congr_fun hT₀ w] at he
  exact he

end TensorAction

variable {C K W D : Type*} [Group C] [Group K]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [LieModule.IsIrreducible ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- Equality of the inducing evaluations determines equality of entire
compact sections, by compact equivariance. -/
theorem plane_section_actions_of_inducing_evaluations
    (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (i : C →* K) (ρ : Representation ℂ C D)
    (τ : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (j Dplus Dminus : τ.IntertwiningMap (coind i ρ)) (x t : ℂ)
    (hj : ∀ z, (j z).val 1 = detectionEvaluation φ z.val)
    (hplus : ∀ z, (Dplus z).val 1 = fullPlaneInducingEvaluation φ x t z.val)
    (hminus : ∀ z, (Dminus z).val 1 = oppositePlaneInducingEvaluation φ x t z.val) :
    Dplus = (x - t + ((k : ℂ) + 1) / 2) • j ∧
      Dminus = (x - t - ((k : ℂ) + 1) / 2) • j := by
  obtain ⟨hp, hm⟩ := realPlane_inducing_evaluations φ hφ k hk v P hv vp vm Pp Pm hgen x t
  constructor
  · apply (coinducedIntertwiningEquiv (U := targetSubmodule (k : ℂ) v) i τ ρ).injective
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    change (Dplus z).val 1 = (x - t + ((k : ℂ) + 1) / 2) • (j z).val 1
    rw [hplus, hj]
    exact LinearMap.congr_fun hp z
  · apply (coinducedIntertwiningEquiv (U := targetSubmodule (k : ℂ) v) i τ ρ).injective
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    change (Dminus z).val 1 = (x - t - ((k : ℂ) + 1) / 2) • (j z).val 1
    rw [hminus, hj]
    exact LinearMap.congr_fun hm z

/-- The operator acts on compact sections. The two projected-action
coefficients are deduced from the inducing evaluations, rather than assumed. -/
theorem plane_compactSection_transition
    (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (i : C →* K) (ρ : Representation ℂ C D)
    (τ : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (j Dplus Dminus : τ.IntertwiningMap (coind i ρ)) (x t : ℂ)
    (hj : ∀ z, (j z).val 1 = detectionEvaluation φ z.val)
    (hplus : ∀ z, (Dplus z).val 1 = fullPlaneInducingEvaluation φ x t z.val)
    (hminus : ∀ z, (Dminus z).val 1 = oppositePlaneInducingEvaluation φ x t z.val)
    (A : coindV i ρ →ₗ[ℂ] coindV i ρ)
    (hinter : A.comp Dplus.toLinearMap = Dminus.toLinearMap)
    (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0) :
    A.comp j.toLinearMap =
      ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  obtain ⟨hp, hm⟩ := plane_section_actions_of_inducing_evaluations φ hφ k hk v P hv
    vp vm Pp Pm hgen i ρ τ j Dplus Dminus x t hj hplus hminus
  apply SectionThree.transition_of_projected_actions
    (E := targetSubmodule (k : ℂ) v) (F := targetSubmodule (k : ℂ) v)
    (V := coindV i ρ) (W := coindV i ρ) A j.toLinearMap j.toLinearMap
    (LinearMap.id) (fun z ↦ ⟨z, rfl⟩) Dplus.toLinearMap Dminus.toLinearMap
    (x - t) (((k : ℂ) + 1) / 2) ?_ ?_ hinter hregular
  · rw [hp, LinearMap.comp_id]
    rfl
  · rw [hm, LinearMap.comp_id]
    rfl

end ClassicalFPP.SectionFour.RealPlane
