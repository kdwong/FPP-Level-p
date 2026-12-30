import AlgebraicFPP.MultiplicityEquality
import AlgebraicFPP.SignatureTransfer

/-! Nondegeneracy on one compact type and equality of the two signatures. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {K U W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ K U} {X : Representation ℂ K W}
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap X →ₗ⋆[ℂ] τ.IntertwiningMap X →ₗ[ℂ] ℂ}

/-- Nondegeneracy on an isotypic subspace implies nondegeneracy on
the multiplicity space. It suffices to test the right radical. -/
theorem IsMultiplicityForm.separatingRight_of_isotypic
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m)
    (hb : (b.domRestrict₁₂ (isotypic τ X) (isotypic τ X)).SeparatingRight) :
    m.SeparatingRight := by
  obtain ⟨p, _, he⟩ := hm
  intro f hf
  have hv (u : U) : toLinearMapl τ X f u = 0 := by
    let y : isotypic τ X := ⟨toLinearMapl τ X f u, ⟨f ⊗ₜ[ℂ] u, rfl⟩⟩
    have hz : y = 0 := by
      apply hb
      rintro ⟨x, w, rfl⟩
      change b (multiplicityEvaluation τ X w) (toLinearMapl τ X f u) = 0
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
      | add w z hw hz => rw [map_add, map_add, LinearMap.add_apply, hw, hz, zero_add]
      | tmul a v =>
        change b (toLinearMapl τ X a v) (toLinearMapl τ X f u) = 0
        rw [he, hf, zero_mul]
    exact congrArg Subtype.val hz
  ext u
  exact hv u

/-- Containment of all copies is exactly containment of the isotypic
subspace. The ambient subspace need not be stable under the group. -/
theorem copiesIn_eq_top_iff_isotypic_le (τ : Representation ℂ K U)
    (X : Representation ℂ K W) (I : Submodule ℂ W) :
    copiesIn (toLinearMapl τ X) I = ⊤ ↔ isotypic τ X ≤ I := by
  constructor
  · intro he
    rintro x ⟨t, rfl⟩
    change multiplicityEvaluation τ X t ∈ I
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact I.zero_mem
    | add t z ht hz => rw [map_add]; exact I.add_mem ht hz
    | tmul f u =>
      have hf : f ∈ copiesIn (toLinearMapl τ X) I := by rw [he]; exact Submodule.mem_top
      exact hf u
  · intro h
    apply top_unique
    intro f _ u
    exact h ⟨f ⊗ₜ[ℂ] u, rfl⟩

variable {L V Z : Type} [Group L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]
  {δ : Representation ℂ L V} {Y : Representation ℂ L Z}
  {H : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ} {I : Submodule ℂ Z}
  [FiniteDimensional ℂ (τ.IntertwiningMap X)] [FiniteDimensional ℂ (δ.IntertwiningMap Y)]

/-- At equal multiplicities the full ambient isotypic subspace lies in
the layer and both indices on the multiplicity spaces agree. -/
theorem MultiplicityInequalities.eq_on_isotypic_of_equal_multiplicities
    (cmp : MultiplicityInequalities (toLinearMapl τ X) (toLinearMapl δ Y) b H I)
    (hb : (b.domRestrict₁₂ (isotypic τ X) (isotypic τ X)).SeparatingRight)
    (hd : finrank ℂ (τ.IntertwiningMap X) = finrank ℂ (δ.IntertwiningMap Y)) :
    isotypic δ Y ≤ I ∧ ∀ m n, IsMultiplicityForm (toLinearMapl τ X) b m →
      IsMultiplicityForm (toLinearMapl δ Y) H n → inertia m ⊤ = inertia n ⊤ := by
  obtain ⟨m, hm⟩ := cmp.1
  obtain ⟨ht, _⟩ := cmp.eq_of_finrank_eq hm (hm.separatingRight_of_isotypic hb) hd
  refine ⟨(copiesIn_eq_top_iff_isotypic_le δ Y I).mp ht, ?_⟩
  intro m' n hm' hn
  obtain ⟨he, hf⟩ := (cmp.eq_of_finrank_eq hm' (hm'.separatingRight_of_isotypic hb) hd).2 n hn
  exact he.trans hf

end ClassicalFPP.ABPTV
