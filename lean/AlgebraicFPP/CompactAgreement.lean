import AlgebraicFPP.CoordinateDerivative
import ClassicalFPP.SectionSevenContraction

/-! A linear map determines a closed subgroup of the product of
two compact groups by the intertwining equation. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes

variable {H K V W : Type} [Group H] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ K W}


def agreement (ρ : Representation ℂ H V) (σ : Representation ℂ K W)
    (f : V →ₗ[ℂ] W) : Subgroup (H × K) where
  carrier := {p | ∀ v, f (ρ p.1 v) = σ p.2 (f v)}
  one_mem' := by
    intro x
    change f (ρ 1 x) = σ 1 (f x)
    rw [map_one,map_one,End.one_apply,End.one_apply]
  mul_mem' := by
    intro a b ha hb v
    change f (ρ (a.1*b.1) v) = σ (a.2*b.2) (f v)
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply,ha,hb]
  inv_mem' := by
    intro a ha v
    change f (ρ a.1⁻¹ v) = σ a.2⁻¹ (f v)
    have h := congrArg (σ a.2⁻¹) (ha (ρ a.1⁻¹ v))
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,
      ← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at h
    exact h.symm

variable [TopologicalSpace H] [TopologicalSpace K]

def ContinuousCoefficients (ρ : Representation ℂ H V) : Prop :=
  ∀ v : V, ∀ l : Dual ℂ V, Continuous (fun h ↦ l (ρ h v))

theorem agreement_closed (hρ : ContinuousCoefficients ρ) (hσ : ContinuousCoefficients σ)
    (f : V →ₗ[ℂ] W) : IsClosed (agreement ρ σ f : Set (H × K)) := by
  have he : (agreement ρ σ f : Set (H × K)) =
      ⋂ (v : V) (l : Dual ℂ W), {p : H × K | l (f (ρ p.1 v)) = l (σ p.2 (f v))} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · exact fun h v l ↦ congrArg l (h v)
    intro h v
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub,h v l,sub_self]
  rw [he]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun l ↦
    isClosed_eq ((hρ v (l.comp f)).comp continuous_fst) ((hσ (f v) l).comp continuous_snd)

theorem ContinuousCoefficients.comp (hρ : ContinuousCoefficients ρ) (p : K →* H)
    (hp : Continuous p) : ContinuousCoefficients (ρ.comp p) :=
  fun v l ↦ (hρ v l).comp hp

theorem ContinuousCoefficients.dual [FiniteDimensional ℂ V] [IsTopologicalGroup H]
    (hρ : ContinuousCoefficients ρ) : ContinuousCoefficients ρ.dual := by
  intro l z
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective z
  exact (hρ v l).comp continuous_inv

theorem ContinuousCoefficients.of_injection (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    {τ : Representation ℂ H W} (hρ : ContinuousCoefficients ρ)
    (ht : ∀ g w, f (τ g w) = ρ g (f w)) : ContinuousCoefficients τ := by
  obtain ⟨q,hq⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro w l
  refine (hρ (f w) (l.comp q)).congr fun g ↦ ?_
  rw [← ht,LinearMap.comp_apply]
  exact congrArg l (LinearMap.congr_fun hq (τ g w))

theorem ContinuousCoefficients.tensor [FiniteDimensional ℂ V] {τ : Representation ℂ H W}
    (hρ : ContinuousCoefficients ρ) (hτ : ContinuousCoefficients τ) :
    ContinuousCoefficients (ρ.tprod τ) := by
  intro x l
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul v w =>
    let b := Module.finBasis ℂ V
    let a := fun i ↦ l.comp (TensorProduct.mk ℂ V W (b i))
    have h : Continuous (fun g ↦ ∑ i, b.coord i (ρ g v) * a i (τ g w)) :=
      continuous_finsetSum _ fun i _ ↦ (hρ v (b.coord i)).mul (hτ w (a i))
    refine h.congr fun g ↦ ?_
    rw [Representation.tprod_apply,TensorProduct.map_tmul]
    change (∑ i, b.coord i (ρ g v) * a i (τ g w)) = _
    conv_rhs => rw [← b.sum_repr (ρ g v),TensorProduct.sum_tmul,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← TensorProduct.smul_tmul',map_smul]
      rfl

end ClassicalFPP.SectionSeven.Axes
