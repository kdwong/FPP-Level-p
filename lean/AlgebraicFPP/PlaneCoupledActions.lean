import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityTransfer

/-! The residual factor and positive exponent blocks may be coupled by
the product of determinants. In particular a negative determinant in
the linear factor may accompany a reversal in the residual group. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K H g l : Type} [Group K] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : l →ₗ⁅ℂ⁆ End ℂ Y}
    {Γ : Set (ℤˣ × End ℂ W)}

/-- The set Γ lists the residual operators and their required determinant
signs. Residual infinitesimal operators have sign +1. The action need
not be a direct product, nor need a reversal exist on the residual side. -/
structure Stable (χ : K →* ℤˣ) (ρ : Representation ℂ K V) (π : g →ₗ⁅ℂ⁆ End ℂ V)
    (Γ : Set (ℤˣ × End ℂ W)) (S : Submodule ℂ (V ⊗[ℂ] W)) : Prop where
  positive : ∀ k, χ k = 1 → ∀ z ∈ S, (ρ k).rTensor W z ∈ S
  lie : ∀ X : g, ∀ z ∈ S, (π X).rTensor W z ∈ S
  paired : ∀ k a, (χ k,a) ∈ Γ → ∀ z ∈ S, TensorProduct.map (ρ k) a z ∈ S

def SimplePart (χ : K →* ℤˣ) (ρ : Representation ℂ K V) (π : g →ₗ⁅ℂ⁆ End ℂ V)
    (Γ : Set (ℤˣ × End ℂ W)) (S : Submodule ℂ (V ⊗[ℂ] W)) : Prop :=
  S ≠ ⊥ ∧ Stable χ ρ π Γ S ∧
  ∀ U ≤ S, Stable χ ρ π Γ U → U = ⊥ ∨ U = S

variable {S : Submodule ℂ (V ⊗[ℂ] W)}
theorem Stable.algebra (h : Stable χ ρ π Γ S) {a : End ℂ V}
    (ha : a ∈ jointActionAlgebra (ρ.comp χ.ker.subtype) π) :
    ∀ z ∈ S, a.rTensor W z ∈ S := by
  refine Algebra.adjoin_induction (p := fun f _ ↦ ∀ z ∈ S, f.rTensor W z ∈ S) ?_ ?_ ?_ ?_ ha
  · rintro _ (⟨k,rfl⟩|⟨X,rfl⟩)
    · exact h.positive k.val k.property
    exact h.lie X
  · intro c z hz
    rw [Algebra.algebraMap_eq_smul_one,LinearMap.rTensor_smul]
    exact S.smul_mem c (show (LinearMap.id : End ℂ V).rTensor W z ∈ S by simpa)
  · intro a b _ _ ha hb z hz
    rw [LinearMap.rTensor_add]
    exact S.add_mem (ha z hz) (hb z hz)
  intro a b _ _ ha hb z hz
  rw [LinearMap.rTensor_mul]
  exact ha _ (hb z hz)

theorem Stable.all_even (h : Stable χ ρ π Γ S) {r : K}
    (T : Orientation χ ρ) (R : Reflection χ r)
    (hi : JointlyIrreducible ρ π) (hs : ScalarEndomorphisms ρ π)
    (cov : ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v))
    (hT : ∀ X v, T.op (π X v) = π X (T.op v))
    (a : End ℂ V) (ha : Preserves T.op T.op a) (z) (hz : z ∈ S) :
    a.rTensor W z ∈ S := by
  let e := Module.Free.chooseBasis ℂ V
  obtain ⟨q,hq⟩ := TensorProduct.eq_repr_basis_left e z
  obtain ⟨b,hb,he⟩ := T.even_dense R hi hs cov hT a ha (q.support.image e)
  have eq : a.rTensor W z = b.rTensor W z := by
    rw [← hq]
    change a.rTensor W (∑ j ∈ q.support, e j ⊗ₜ[ℂ] q j) =
      b.rTensor W (∑ j ∈ q.support, e j ⊗ₜ[ℂ] q j)
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,he _ (Finset.mem_image_of_mem _ hi)]
  rw [eq]
  exact h.algebra hb _ hz

theorem Stable.transfer (h : Stable χ ρ π Γ S) {r : K}
    (T : Orientation χ ρ) (R : Reflection χ r)
    (U : Orientation ψ σ) (hU : ∀ X v, U.op (δ X v) = δ X (U.op v)) :
    Stable ψ σ δ Γ (ParityTensor.transfer U.op T.op S) := by
  constructor
  · intro k hk z hz f hf
    rw [← LinearMap.rTensor_comp_apply]
    apply hz
    intro x
    exact (hf (σ k x)).trans (congrArg f (by rw [U.twist,hk,signValue_one,one_smul]))
  · intro X z hz f hf
    rw [← LinearMap.rTensor_comp_apply]
    exact hz _ (fun x ↦ (hf (δ X x)).trans (congrArg f (hU X x)))
  intro k a hka z hz f hf
  obtain ⟨b,hb⟩ : ∃ b, χ b = ψ k := by
    rcases Int.units_eq_one_or (ψ k) with e|e
    · exact ⟨1, (map_one χ).trans e.symm⟩
    exact ⟨r, R.sign.trans e.symm⟩
  let v := (ρ b⁻¹).comp (f.comp (σ k))
  have hv : Preserves U.op T.op v := by
    intro x
    have hb' : χ b⁻¹ = ψ k := by rw [map_inv, hb, Int.units_inv_eq_self]
    simp only [v,LinearMap.comp_apply,T.twist,hb',hf (σ k x),U.twist,map_smul,smul_smul,
      signValue_square,one_smul]
  have e : (f.rTensor W).comp (TensorProduct.map (σ k) a) =
      (TensorProduct.map (ρ b) a).comp (v.rTensor W) := by
    apply TensorProduct.ext'
    intro x w
    have hx : ρ b (ρ b⁻¹ (f (σ k x))) = f (σ k x) := by
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,TensorProduct.map_tmul,v,hx]
  exact (LinearMap.congr_fun e z).symm ▸ h.paired b a (by rwa [hb]) _ (hz _ hv)

#print axioms Stable.all_even
#print axioms Stable.transfer
end ClassicalFPP.SectionSeven.ParityTensor
