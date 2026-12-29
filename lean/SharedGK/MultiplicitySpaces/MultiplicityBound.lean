import SharedGK.HermitianForms.DefiniteIndexBounds
import SharedGK.MultiplicitySpaces.MultiplicitySignatures
import ClassicalFPP.CompactOrthogonality

/-! Comparison of inertia on copies with inertia on their evaluation image. -/

noncomputable section
open Module
open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {U W M : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
  {m : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ U] in
private theorem symmetric_reference (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hp : ∀ v, v ≠ 0 → ∃ d : ℝ, 0 < d ∧ p v v = (d : ℂ)) : p.IsSymm := by
  have hd (x : U) : (p x x).im = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨d, _, he⟩ := hp x hx
    rw [he, Complex.ofReal_im]
  constructor
  intro x y
  have h₁ := hd (x + y)
  have h₂ := hd (x + Complex.I • y)
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.I_im, Complex.I_re,
    hd x, hd y] at h₁ h₂
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- A sesquilinear form whose nonzero diagonal entries are positive real
numbers admits an orthonormal basis. Symmetry follows by polarization. -/
theorem orthonormal_basis_of_positive_reference (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hp : ∀ v, v ≠ 0 → ∃ d : ℝ, 0 < d ∧ p v v = (d : ℂ)) :
    ∃ u : Module.Basis (Fin (finrank ℂ U)) ℂ U, ∀ i j, p (u i) (u j) = if i = j then 1 else 0 := by
  have hpos (v : U) (hv : v ≠ 0) : 0 < (p v v).re := by
    obtain ⟨d, hd, he⟩ := hp v hv
    rwa [he, Complex.ofReal_re]
  let : InnerProductSpace.Core ℂ U := positiveHermitianCore p (symmetric_reference p hp) hpos
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore inferInstance
  let u := stdOrthonormalBasis ℂ U
  exact ⟨u.toBasis, orthonormal_iff_ite.mp u.orthonormal⟩

/-- A definite family of copies contributes its dimension times the dimension
of the compact type to the corresponding index. This applies to the copies
whose images lie in any prescribed bottom layer. -/
theorem IsMultiplicityForm.mul_definiteIndex_le (hm : IsMultiplicityForm E b m)
    (S : Submodule ℂ M) (T : Submodule ℂ W)
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hT : S ≤ copiesIn E T) (s : ℝ) :
    finrank ℂ U * sSup (definiteDimensions m S s) ≤ sSup (definiteDimensions b T s) := by
  classical
  let d := finrank ℂ U
  let n := sSup (definiteDimensions m S s)
  obtain ⟨f, _, hf⟩ := definiteIndex_attained m S s
  obtain ⟨p, hp, h⟩ := hm
  obtain ⟨u, hu⟩ := orthonormal_basis_of_positive_reference p hp
  let A : (Fin d → Fin n → ℂ) →ₗ[ℂ] W :=
    { toFun := fun x ↦ ∑ i, E (f (x i) : M) (u i)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, Submodule.coe_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, map_smul, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
          Finset.smul_sum, RingHom.id_apply] }
  let F := A.codRestrict T (by
    intro x
    change (∑ i, E (f (x i) : M) (u i)) ∈ T
    exact T.sum_mem (fun i _ ↦ hT (f (x i)).property (u i)))
  have hF (x : Fin d → Fin n → ℂ) (hx : x ≠ 0) : 0 < s * (b (F x : W) (F x : W)).re := by
    change 0 < s * (b (∑ i, E (f (x i) : M) (u i)) (∑ i, E (f (x i) : M) (u i))).re
    simp only [map_sum, LinearMap.sum_apply, h, hu, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : x i = 0
      · simp [hi]
      exact (hf _ hi).le
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, Finset.mem_univ i, hf _ hi⟩
  simpa [Module.finrank_pi_fintype, d, n] using finrank_le_definiteIndex b T s F hF

end ClassicalFPP.ABPTV
