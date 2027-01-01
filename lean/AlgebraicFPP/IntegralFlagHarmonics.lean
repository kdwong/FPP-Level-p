import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSphereExtension
import ClassicalFPP.SectionSixRankOne

/-! Only constants and linear spherical harmonics occur at the end of the inducing flag. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

namespace EndRestriction
variable {G : Type} [Group G]


variable {r : G →* K} {q : G → Option (Fin R.d) → ℂ}
    (B : Coordinates (R := R) α ρ r q) {n : ℕ}

def harmonics {d : ℕ} (q : G → Option (Fin d) → ℂ) : Submodule ℂ (G → ℂ) :=
  (ℂ ∙ (fun _ : G ↦ (1 : ℂ))) ⊔ Submodule.span ℂ (Set.range fun l : G ↦ fun k : G ↦ q (k * l) none)

local notation "V" => R.LargeSpace ⊗[ℂ] R.ColumnSpace n

theorem restricted_weight (f : Dual ℂ (V)) (hf : ∀ i,
    (∃ l : G, ∀ k, q k i = q (k*l) none) ∨ ∀ y, f (B.axis i ⊗ₜ[ℂ] y) = 0)
    (x : R.LargeSpace) (y : R.ColumnSpace n) :
    (fun k ↦ f (α (r k) x ⊗ₜ[ℂ] y)) ∈ harmonics q := by
  induction B.total x using Submodule.span_induction with
  | mem z h =>
    rcases h with h|⟨l,rfl⟩
    · apply (le_sup_left : ℂ ∙ (fun _ : G ↦ (1 : ℂ)) ≤ harmonics q)
      exact Submodule.mem_span_singleton.mpr ⟨f (z ⊗ₜ[ℂ] y), by
        funext k
        simp only [Pi.smul_apply,smul_eq_mul,mul_one,h k]⟩
    have he : (fun k : G ↦ f (α (r k) (α (r l) (B.axis none)) ⊗ₜ[ℂ] y)) =
        ∑ i, f (B.axis i ⊗ₜ[ℂ] y) • (fun k : G ↦ q (k*l) i) := by
      funext k
      rw [← Module.End.mul_apply,← map_mul,← map_mul,B.orbit,TensorProduct.sum_tmul,
        map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← TensorProduct.smul_tmul',map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    rcases hf i with ⟨s,hs⟩|hz
    · apply Submodule.smul_mem
      apply (le_sup_right : Submodule.span ℂ (Set.range fun l : G ↦ fun k : G ↦ q (k*l) none)
        ≤ harmonics q)
      exact Submodule.subset_span ⟨l*s,funext fun k ↦ by rw [hs, mul_assoc]⟩
    · rw [hz,zero_smul]
      exact Submodule.zero_mem _
  | zero => simp only [map_zero,TensorProduct.zero_tmul]; exact (harmonics q).zero_mem
  | add x z _ _ hx hz =>
    simp only [map_add,TensorProduct.add_tmul]
    exact (harmonics q).add_mem hx hz
  | smul a z _ hz =>
    simp only [map_smul,← TensorProduct.smul_tmul']
    exact (harmonics q).smul_mem a hz

theorem coefficient (φ : Dual ℂ U) (hs : Symmetries B φ τ)
    (h : InColumns (R := R) α ρ τ) (u : U) :
    (fun k ↦ φ (τ (r k) u)) ∈ harmonics q := by
  obtain ⟨n,j,hj⟩ := h
  obtain ⟨f,hf,ht⟩ := extend B φ j hj hs Finset.univ
  have he : (fun k : G ↦ φ (τ (r k) u)) = (fun k ↦ f ((α.tprod (R.columnRepresentation ρ n)) (r k) (j u))) := by
    funext k
    rw [← j.isIntertwining,hf]
  rw [he]
  generalize j u = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact (harmonics q).zero_mem
  | tmul x y =>
    simpa only [Representation.tprod_apply,TensorProduct.map_tmul,fixed B] using
      restricted_weight B f (fun i ↦ ht i (Finset.mem_univ _)) x y
  | add x y hx hy =>
    simp only [map_add]
    exact (harmonics q).add_mem hx hy

#print axioms coefficient
end EndRestriction
end ClassicalFPP.SectionSix.IntegralDatum
