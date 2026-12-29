import SharedGK.MultiplicitySpaces.MultiplicityBound
import SharedGK.MultiplicitySpaces.MultiplicityVectors
import SharedGK.HermitianForms.HermitianInertiaDimension

/-! The signatures on the isotypic component and on the multiplicity space. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

set_option autoImplicit false

/-- A signed index is positive exactly when the subspace contains a
vector on which the diagonal has that sign. -/
theorem definiteIndex_pos_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (T : Submodule ℂ W)
    [FiniteDimensional ℂ T] (s : ℝ) :
    0 < sSup (definiteDimensions b T s) ↔ ∃ v ∈ T, 0 < s * (b v v).re := by
  constructor
  · intro h
    obtain ⟨f, _, hf⟩ := definiteIndex_attained b T s
    let x : Fin (sSup (definiteDimensions b T s)) → ℂ := fun _ ↦ 1
    have hx : x ≠ 0 := fun he ↦ one_ne_zero (congrFun he ⟨0, h⟩)
    exact ⟨f x, (f x).property, hf x hx⟩
  · rintro ⟨v, hv, h⟩
    let f : ℂ →ₗ[ℂ] T := LinearMap.toSpanSingleton ℂ T ⟨v, hv⟩
    have hf (a : ℂ) (ha : a ≠ 0) : 0 < s * (b (f a : W) (f a : W)).re := by
      change 0 < s * (b (a • v) (a • v)).re
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm a (conj a), ← Complex.normSq_eq_conj_mul_self,
        Complex.re_ofReal_mul, mul_left_comm]
      exact mul_pos (Complex.normSq_pos.mpr ha) h
    exact lt_of_lt_of_le (by simp : 0 < finrank ℂ ℂ) (finrank_le_definiteIndex b T s f hf)

namespace ABPTV

variable {K U W : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [Nontrivial U] [FiniteDimensional ℂ U]
  {τ : Representation ℂ K U} {X : Representation ℂ K W}
  [FiniteDimensional ℂ (τ.IntertwiningMap X)]
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap X →ₗ⋆[ℂ] τ.IntertwiningMap X →ₗ[ℂ] ℂ}

set_option maxHeartbeats 400000 in
/-- With nondegenerate multiplicity form, the positive and negative indices
of the isotypic component are the corresponding multiplicity indices times
the dimension of the type. -/
theorem IsMultiplicityForm.isotypic_inertia (hm : IsMultiplicityForm (toLinearMapl τ X) b m)
    (hb : b.IsSymm) (hn : m.SeparatingRight) :
    inertia b (isotypic τ X) =
      (finrank ℂ U * (inertia m ⊤).1, finrank ℂ U * (inertia m ⊤).2) := by
  letI : FiniteDimensional ℂ (isotypic τ X) :=
    inferInstanceAs (FiniteDimensional ℂ (multiplicityEvaluation τ X).range)
  have hcopy : (⊤ : Submodule ℂ (τ.IntertwiningMap X)) ≤
      copiesIn (toLinearMapl τ X) (isotypic τ X) := by
    intro f _ v
    exact ⟨f ⊗ₜ[ℂ] v, rfl⟩
  have hp : finrank ℂ U * (inertia m ⊤).1 ≤ (inertia b (isotypic τ X)).1 :=
    hm.mul_definiteIndex_le ⊤ _ hcopy 1
  have hq : finrank ℂ U * (inertia m ⊤).2 ≤ (inertia b (isotypic τ X)).2 :=
    hm.mul_definiteIndex_le ⊤ _ hcopy (-1)
  have h := (inertia_add_le_finrank b (isotypic τ X)).trans
    (LinearMap.finrank_range_le (multiplicityEvaluation τ X))
  rw [Module.finrank_tensorProduct, Nat.mul_comm, ← inertia_add_eq_finrank (hm.isSymm hb) hn,
    Nat.mul_add] at h
  exact Prod.ext (by omega) (by omega)

/-- The negative index in §2.1 is positive if and only if the whole
isotypic component contains a vector of negative norm. -/
theorem IsMultiplicityForm.negative_in_isotypic_iff
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (hb : b.IsSymm) (hn : m.SeparatingRight) :
    0 < (inertia m ⊤).2 ↔ ∃ v ∈ isotypic τ X, (b v v).re < 0 := by
  refine ⟨hm.negative_in_isotypic, ?_⟩
  intro h
  letI : FiniteDimensional ℂ (isotypic τ X) :=
    inferInstanceAs (FiniteDimensional ℂ (multiplicityEvaluation τ X).range)
  have h' : 0 < (inertia b (isotypic τ X)).2 :=
    (definiteIndex_pos_iff b (isotypic τ X) (-1)).mpr (by simpa using h)
  rw [hm.isotypic_inertia hb hn] at h'
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at h'

end ABPTV
end ClassicalFPP
