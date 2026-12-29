import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Data.Complex.Basic

/-! Determinants and traces of an invariant subspace and its quotient. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {U W V : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem product_triangular_matrix
    (a : Module.End ℂ (U × W)) (aU : Module.End ℂ U) (aW : Module.End ℂ W)
    (hU : ∀ u, a (u, 0) = (aU u, 0)) (hW : ∀ w, (a (0, w)).2 = aW w) :
    let bU := Module.finBasis ℂ U
    let bW := Module.finBasis ℂ W
    LinearMap.toMatrix (bU.prod bW) (bU.prod bW) a =
      Matrix.fromBlocks (LinearMap.toMatrix bU bU aU)
        (Matrix.of fun i j ↦ bU.repr (a (0, bW j)).1 i) 0 (LinearMap.toMatrix bW bW aW) := by
  intro bU bW
  ext i j
  cases i <;> cases j <;>
    simp only [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hU, hW,
      map_zero, Finsupp.zero_apply, Matrix.zero_apply, Matrix.of_apply]

/-- An endomorphism preserving the first summand has determinant equal
to the product and trace equal to the sum of its induced diagonal actions.
The action on the complementary summand may have an off-diagonal term. -/
theorem product_filtered_determinant_trace
    (a : Module.End ℂ (U × W)) (aU : Module.End ℂ U) (aW : Module.End ℂ W)
    (hU : ∀ u, a (u, 0) = (aU u, 0)) (hW : ∀ w, (a (0, w)).2 = aW w) :
    a.det = aU.det * aW.det ∧
      LinearMap.trace ℂ (U × W) a = LinearMap.trace ℂ U aU + LinearMap.trace ℂ W aW := by
  have hm := product_triangular_matrix a aU aW hU hW
  constructor
  · rw [← LinearMap.det_toMatrix ((Module.finBasis ℂ U).prod (Module.finBasis ℂ W)), hm,
      Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  · rw [LinearMap.trace_eq_matrix_trace ℂ ((Module.finBasis ℂ U).prod (Module.finBasis ℂ W)), hm,
      LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ U),
      LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ W)]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- The determinant and trace identities for an invariant-subspace
filtration, expressed in any linear splitting of its quotient.
No equivariance of that splitting is required. -/
theorem filtered_determinant_trace (E : (U × W) ≃ₗ[ℂ] V)
    (a : Module.End ℂ V) (aU : Module.End ℂ U) (aW : Module.End ℂ W)
    (hU : ∀ u, a (E (u, 0)) = E (aU u, 0))
    (hW : ∀ w, (E.symm (a (E (0, w)))).2 = aW w) :
    a.det = aU.det * aW.det ∧
      LinearMap.trace ℂ V a = LinearMap.trace ℂ U aU + LinearMap.trace ℂ W aW := by
  let f := E.symm.conj a
  have hleft (u : U) : f (u, 0) = (aU u, 0) := by
    change E.symm (a (E (u, 0))) = _
    rw [hU, E.symm_apply_apply]
  have hh := product_filtered_determinant_trace f aU aW hleft hW
  have hd : f.det = a.det := by
    change (E.symm.toLinearMap.comp (a.comp E.toLinearMap)).det = a.det
    exact LinearMap.det_conj a E.symm
  have ht : LinearMap.trace ℂ (U × W) f = LinearMap.trace ℂ V a :=
    LinearMap.trace_conj' a E.symm
  exact ⟨hd.symm.trans hh.1, ht.symm.trans hh.2⟩

/-- Trace additivity on a split short exact sequence. The splitting
need only be linear. The kernel and quotient maps intertwine the
specified endomorphisms. -/
theorem trace_of_split_exact (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V)
    (hi : Function.Injective i) (hex : LinearMap.range i = LinearMap.ker p)
    (hs : p.comp s = LinearMap.id)
    (a : Module.End ℂ V) (aU : Module.End ℂ U) (aW : Module.End ℂ W)
    (hU : a.comp i = i.comp aU) (hW : p.comp a = aW.comp p) :
    LinearMap.trace ℂ V a = LinearMap.trace ℂ U aU + LinearMap.trace ℂ W aW := by
  let F := i.coprod s
  have hp (v : U × W) : p (F v) = v.2 := by
    have hi0 : p (i v.1) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i v.1)
    have hs' : p (s v.2) = v.2 := LinearMap.congr_fun hs v.2
    change p (i v.1 + s v.2) = _
    rw [map_add, hi0, hs', zero_add]
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h₂ : x.2 = y.2 := (hp x).symm.trans ((congrArg p hxy).trans (hp y))
      have h₁ : x.1 = y.1 := by
        apply hi
        change i x.1 + s x.2 = i y.1 + s y.2 at hxy
        rw [h₂] at hxy
        exact add_right_cancel hxy
      exact Prod.ext h₁ h₂
    · intro v
      have hz : v - s (p v) ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, show p (s (p v)) = p v from LinearMap.congr_fun hs _, sub_self]
      obtain ⟨u, hu⟩ := show v - s (p v) ∈ LinearMap.range i by rwa [hex]
      exact ⟨(u, p v), by change i u + s (p v) = v; rw [hu, sub_add_cancel]⟩
  let E := LinearEquiv.ofBijective F hF
  apply (filtered_determinant_trace E a aU aW ?_ ?_).2
  · intro u
    change a (i u + s 0) = i (aU u) + s 0
    rw [map_zero, add_zero, add_zero]
    exact LinearMap.congr_fun hU u
  · intro w
    have he (v : V) : (E.symm v).2 = p v :=
      (hp (E.symm v)).symm.trans (congrArg p (E.apply_symm_apply v))
    rw [he, show p (a (E (0, w))) = aW (p (E (0, w))) from LinearMap.congr_fun hW _]
    exact congrArg aW (hp (0, w))

end ClassicalFPP.SectionFour
