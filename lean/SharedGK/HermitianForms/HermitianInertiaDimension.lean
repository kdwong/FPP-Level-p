import Mathlib.LinearAlgebra.Projection
import SharedGK.HermitianForms.Inertia
import ClassicalFPP.FiniteHermitianAdjoint
import ClassicalFPP.HermitianMultiplicityTrace

/-! The dimension identity for the signature in §2.1. -/

noncomputable section
open scoped ComplexConjugate
open Module

namespace ClassicalFPP

set_option autoImplicit false
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

private theorem positive_sup_positive_line (hb : b.IsSymm)
    {P : Submodule ℂ V} (hp : ∀ x ∈ P, x ≠ 0 → 0 < (b x x).re)
    {y : V} (hy : 0 < (b y y).re) (ho : ∀ x ∈ P, b x y = 0) :
    ∀ z ∈ P ⊔ Submodule.span ℂ {y}, z ≠ 0 → 0 < (b z z).re := by
  intro z hz hn
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hxy := ho x hx
  have hyx : b y x = 0 := by rw [← hb.eq x y, hxy, map_zero]
  have hd : (b (x + a • y) (x + a • y)).re =
      (b x x).re + Complex.normSq a * (b y y).re := by
    simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, hxy, hyx, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, mul_comm a (conj a), ← Complex.normSq_eq_conj_mul_self,
      Complex.add_re, Complex.re_ofReal_mul]
  rw [hd]
  by_cases hx₀ : x = 0
  · have ha : a ≠ 0 := fun h ↦ hn (by rw [hx₀, h, zero_smul, zero_add])
    rw [hx₀, map_zero, Complex.zero_re, zero_add]
    exact mul_pos (Complex.normSq_pos.mpr ha) hy
  exact add_pos_of_pos_of_nonneg (hp x hx hx₀) (mul_nonneg (Complex.normSq_nonneg _) hy.le)

private theorem orthogonal_of_isotropic_nonpos (hb : b.IsSymm)
    {T : Submodule ℂ V} (ht : ∀ x ∈ T, (b x x).re ≤ 0)
    {x : V} (hx : x ∈ T) (h₀ : (b x x).re = 0) (y : V) (hy : y ∈ T) : b x y = 0 := by
  by_contra hn
  have hxx : b x x = 0 :=
    Complex.ext h₀ (Complex.conj_eq_iff_im.mp (hb.eq x x))
  let w := (b x y)⁻¹ • y
  have hw : w ∈ T := T.smul_mem _ hy
  have hxw : b x w = 1 := by
    dsimp only [w]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hwx : b w x = 1 := by rw [← hb.eq x w, hxw, map_one]
  let r : ℝ := 1 - (b w w).re / 2
  have h := ht _ (T.add_mem hw (T.smul_mem (r : ℂ) hx))
  have he : b (w + (r : ℂ) • x) (w + (r : ℂ) • x) = b w w + r + r := by
    simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, hxw, hwx, hxx, mul_zero, mul_one, add_zero]
    simp
  rw [he, Complex.add_re, Complex.add_re, Complex.ofReal_re] at h
  dsimp only [r] at h
  linarith

private theorem exists_hermitian_complements [FiniteDimensional ℂ V]
    (hb : b.IsSymm) (hnd : b.SeparatingRight) :
    ∃ P T : Submodule ℂ V, IsCompl P T ∧ (∀ x ∈ P, ∀ y ∈ T, b x y = 0) ∧
      (∀ x ∈ P, x ≠ 0 → 0 < (b x x).re) ∧ (∀ x ∈ T, x ≠ 0 → (b x x).re < 0) := by
  let S : Set (Submodule ℂ V) := {P | ∀ x ∈ P, x ≠ 0 → 0 < (b x x).re}
  have hS : S.Nonempty := ⟨⊥, fun x hx hn ↦ (hn (by simpa using hx)).elim⟩
  obtain ⟨P, hp, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℂ V) S hS
  change ∀ x ∈ P, x ≠ 0 → 0 < (b x x).re at hp
  let H := (b.comp P.subtype).compl₂ P.subtype
  have hH : H.SeparatingRight := (nondegenerate_of_diagonal_positive H
    (fun x hx ↦ hp x x.property (fun h ↦ hx (Subtype.ext h)))).2
  obtain ⟨A, hA⟩ := exists_finiteHermitianAdjoint H hH b P.subtype
  have hproj (x : P) : A (x : V) = x := by
    apply sub_eq_zero.mp
    apply hH
    intro z
    rw [map_sub, hA]
    exact sub_self _
  let T := LinearMap.ker A
  have hc : IsCompl P T := LinearMap.isCompl_of_proj hproj
  have ho (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ T) : b x y = 0 := by
    have e := hA ⟨x, hx⟩ y
    rw [LinearMap.mem_ker.mp hy, map_zero] at e
    exact e.symm
  have ht (y : V) (hy : y ∈ T) : (b y y).re ≤ 0 := by
    by_contra! h
    have hle : P ≤ P ⊔ Submodule.span ℂ {y} := le_sup_left
    have hsup : P ⊔ Submodule.span ℂ {y} ∈ S :=
      positive_sup_positive_line hb hp h (fun x hx ↦ ho x hx y hy)
    have heq : P = P ⊔ Submodule.span ℂ {y} :=
      le_antisymm hle (by
        by_contra hn
        exact hmax _ hsup (lt_of_le_not_ge hle hn))
    have hy' : y ∈ P := by
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
    rw [ho y hy' y hy, Complex.zero_re] at h
    exact lt_irrefl _ h
  refine ⟨P, T, hc, ho, hp, ?_⟩
  intro x hx hn
  by_contra! h
  apply hn
  apply hnd
  intro v
  have hv : v ∈ P ⊔ T := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  have hwx := orthogonal_of_isotropic_nonpos hb ht hx (le_antisymm (ht x hx) h) w hw
  rw [map_add, LinearMap.add_apply, ho y hy x hx, ← hb.eq x w, hwx, map_zero, add_zero]

/-- A finite-dimensional nondegenerate Hermitian space admits complementary
orthogonal subspaces on which the form is positive and negative definite. -/
theorem exists_hermitianSignatureDecomposition (hb : b.IsSymm) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] (hnd : ((b.comp S.subtype).compl₂ S.subtype).SeparatingRight) :
    Nonempty (HermitianSignatureDecomposition b S) := by
  have hs : ((b.comp S.subtype).compl₂ S.subtype).IsSymm :=
    ⟨fun x y ↦ hb.eq x y⟩
  obtain ⟨P, T, hc, ho, hp, ht⟩ := exists_hermitian_complements hs hnd
  exact ⟨⟨P, T, hc, ho, hp, ht⟩⟩

/-- For a nondegenerate Hermitian multiplicity form the sum of the two
indices is the multiplicity, as in §2.1. -/
theorem inertia_add_eq_finrank [FiniteDimensional ℂ V]
    (hb : b.IsSymm) (hnd : b.SeparatingRight) :
    (inertia b ⊤).1 + (inertia b ⊤).2 = finrank ℂ V := by
  have h : ((b.comp (⊤ : Submodule ℂ V).subtype).compl₂ (⊤ : Submodule ℂ V).subtype).SeparatingRight :=
    fun x hx ↦ Subtype.ext (hnd x (fun y ↦ hx ⟨y, Submodule.mem_top⟩))
  obtain ⟨D⟩ := exists_hermitianSignatureDecomposition hb ⊤ h
  rw [D.inertia_eq]
  exact (Submodule.finrank_add_eq_of_isCompl D.complement).trans (finrank_top ℂ V)

end ClassicalFPP
