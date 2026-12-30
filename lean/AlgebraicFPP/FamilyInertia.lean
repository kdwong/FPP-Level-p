import AlgebraicFPP.HermitianRadical
import SharedGK.MultiplicitySpaces.MultiplicityBound
import SharedGK.MultiplicitySpaces.MultiplicityIsotypic

/-! Inertia on the sum of any family of copies, including singular restrictions. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

section General

variable {U W M : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ U] in
private theorem projected_evaluation_eq (hm : IsMultiplicityForm E b m)
    (S : Submodule ℂ M) (K : Submodule ℂ S) (π : S →ₗ[ℂ] K)
    (hπ : ∀ x y : S, m (π x : S) (π y : S) = m x y) :
    let e := TensorProduct.lift (E.comp S.subtype)
    let p := (K.subtype.comp π).rTensor U
    ∀ x y : S ⊗[ℂ] U, b (e (p x)) (e (p y)) = b (e x) (e y) := by
  obtain ⟨p, _, h⟩ := hm
  intro e j x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul x u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul y v =>
      change b (E (π x : S) u) (E (π y : S) v) = b (E x u) (E y v)
      rw [h, h, hπ]

/-- Let T be the sum of the images of a family S of copies of U.
Each index of the form on T is the corresponding index on S times
the dimension of U. No assumption of nondegeneracy or injectivity of
the evaluation map is required. -/
theorem IsMultiplicityForm.family_inertia (hm : IsMultiplicityForm E b m) (hs : m.IsSymm)
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] :
    inertia b (TensorProduct.lift (E.comp S.subtype)).range =
      (finrank ℂ U * (inertia m S).1, finrank ℂ U * (inertia m S).2) := by
  let e := TensorProduct.lift (E.comp S.subtype)
  have hT : S ≤ copiesIn E e.range := by
    intro x hx u
    exact ⟨(⟨x, hx⟩ : S) ⊗ₜ[ℂ] u, rfl⟩
  have hp : finrank ℂ U * (inertia m S).1 ≤ (inertia b e.range).1 :=
    hm.mul_definiteIndex_le S e.range hT 1
  have hn : finrank ℂ U * (inertia m S).2 ≤ (inertia b e.range).2 :=
    hm.mul_definiteIndex_le S e.range hT (-1)
  obtain ⟨K, π, _, hπ, hdim⟩ := exists_hermitian_projection hs S
  obtain ⟨g, hg⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  let f := e.comp (K.subtype.rTensor U)
  let t : e.range →ₗ[ℂ] f.range :=
    f.rangeRestrict.comp ((π.rTensor U).comp g)
  have he (x : e.range) : b (t x : W) (t x : W) = b x x := by
    have hx : e (g x) = x := congrArg Subtype.val (LinearMap.congr_fun hg x)
    have h := projected_evaluation_eq hm S K π hπ (g x) (g x)
    have hf : f.comp (π.rTensor U) = e.comp ((K.subtype.comp π).rTensor U) := by
      apply TensorProduct.ext'
      intro v w
      rfl
    change b ((f.comp (π.rTensor U)) (g x)) ((f.comp (π.rTensor U)) (g x)) = _
    rw [hf]
    exact h.trans (by change b (e (g x)) (e (g x)) = _; rw [hx])
  have hu : inertia b e.range ≤ inertia b f.range :=
    inertia_le_of_diagonal (b := b) (h := b) (S := e.range) (T := f.range) t he
  have h := (Nat.add_le_add hu.1 hu.2).trans
    ((inertia_add_le_finrank b f.range).trans (LinearMap.finrank_range_le f))
  rw [Module.finrank_tensorProduct, Nat.mul_comm, hdim, Nat.mul_add] at h
  change inertia b e.range = _
  exact Prod.ext (by omega) (by omega)

end General

variable {G U W : Type} [Group G] [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ G U} {X : Representation ℂ G W}
  [FiniteDimensional ℂ (τ.IntertwiningMap X)]
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : τ.IntertwiningMap X →ₗ⋆[ℂ] τ.IntertwiningMap X →ₗ[ℂ] ℂ}

/-- The multiplicity and isotypic signatures differ by the dimension of
the type even when the Hermitian multiplicity form is degenerate. -/
theorem IsMultiplicityForm.isotypic_inertia_of_symm
    (hm : IsMultiplicityForm (toLinearMapl τ X) b m) (hs : m.IsSymm) :
    inertia b (isotypic τ X) =
      (finrank ℂ U * (inertia m ⊤).1, finrank ℂ U * (inertia m ⊤).2) := by
  let S := (⊤ : Submodule ℂ (τ.IntertwiningMap X))
  let e := TensorProduct.lift ((toLinearMapl τ X).comp S.subtype)
  have ht : e.range = isotypic τ X := by
    have he : e = (multiplicityEvaluation τ X).comp (S.subtype.rTensor U) := by
      apply TensorProduct.ext'
      intro v w
      rfl
    let i : τ.IntertwiningMap X →ₗ[ℂ] S := LinearMap.id.codRestrict S (fun _ ↦ Submodule.mem_top)
    have hi : e.comp (i.rTensor U) = multiplicityEvaluation τ X := by
      apply TensorProduct.ext'
      intro v w
      rfl
    apply le_antisymm
    · rw [he]
      exact LinearMap.range_comp_le_range _ _
    · change (multiplicityEvaluation τ X).range ≤ _
      rw [← hi]
      exact LinearMap.range_comp_le_range _ _
  rw [← ht]
  exact hm.family_inertia hs S

end ClassicalFPP.ABPTV
