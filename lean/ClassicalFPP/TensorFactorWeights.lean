import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Detection of diagonal weight conditions on the factors of a tensor product. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {K I U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

private def tensorLeftCoordinate (b : Module.Basis I K U) (i : I) : U ⊗[K] V →ₗ[K] V := by
  classical
  exact (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisLeft b).toLinearMap

private theorem tensorLeftCoordinate_tmul (b : Module.Basis I K U) (i : I) (u : U) (v : V) :
    tensorLeftCoordinate b i (u ⊗ₜ[K] v) = b.repr u i • v := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b u v i

private theorem tensorLeftCoordinate_detects (b : Module.Basis I K U) (t : U ⊗[K] V)
    (ht : t ≠ 0) : ∃ i, tensorLeftCoordinate b i t ≠ 0 := by
  classical
  by_contra! h
  apply ht
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  exact h i

private theorem tensorLeftCoordinate_diagonal (b : Module.Basis I K U) (L : Module.End K U)
    (χ : I → K) (hb : ∀ i, L (b i) = χ i • b i) (i : I) (z : U ⊗[K] V) :
    tensorLeftCoordinate b i (TensorProduct.map L LinearMap.id z) = χ i • tensorLeftCoordinate b i z := by
  classical
  have hcoord : (b.coord i).comp L = χ i • b.coord i := by
    apply b.ext
    intro l
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
    by_cases h : i = l
    · subst l
      rfl
    · have hz : b.coord i (b l) = 0 := by simp [Module.Basis.coord_apply, h, Ne.symm h]
      rw [hz, smul_zero, smul_zero]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, tensorLeftCoordinate_tmul]
    have h := LinearMap.congr_fun hcoord u
    change b.repr (L u) i = χ i • b.repr u i at h
    rw [h, smul_smul, smul_eq_mul]

/-- A nonzero eigenvector for endomorphisms acting diagonally on one
factor has their simultaneous eigenvalues on some basis vector of that factor. -/
theorem tensorFactor_eigenvalues_left {G : Type*} (b : Module.Basis I K U)
    (L : G → Module.End K U) (χ : G → I → K) (a : G → K)
    (hb : ∀ g i, L g (b i) = χ g i • b i)
    (t : U ⊗[K] V) (ht : t ≠ 0)
    (he : ∀ g, TensorProduct.map (L g) LinearMap.id t = a g • t) :
    ∃ i, ∀ g, χ g i = a g := by
  classical
  obtain ⟨i, hi⟩ := tensorLeftCoordinate_detects b t ht
  refine ⟨i, fun g ↦ ?_⟩
  have h := tensorLeftCoordinate_diagonal b (L g) (χ g) (hb g) i t
  rw [he, map_smul] at h
  exact (smul_left_injective K hi h).symm

/-- If a simultaneous eigenvalue occurs at only one basis index of the
first factor, a tensor of that weight is a pure tensor with that basis vector. -/
theorem tensorFactor_eigenline_left {G : Type*} (b : Module.Basis I K U)
    (L : G → Module.End K U) (χ : G → I → K) (a : G → K) (i₀ : I)
    (hb : ∀ g i, L g (b i) = χ g i • b i)
    (hu : ∀ i, (∀ g, χ g i = a g) → i = i₀)
    (t : U ⊗[K] V) (he : ∀ g, TensorProduct.map (L g) LinearMap.id t = a g • t) :
    ∃ v : V, t = b i₀ ⊗ₜ[K] v := by
  classical
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  refine ⟨tensorLeftCoordinate b i₀ t, E.injective ?_⟩
  ext i
  change tensorLeftCoordinate b i t = tensorLeftCoordinate b i (b i₀ ⊗ₜ[K] tensorLeftCoordinate b i₀ t)
  rw [tensorLeftCoordinate_tmul]
  by_cases hi : i = i₀
  · subst i
    simp
  · have hz : tensorLeftCoordinate b i t = 0 := by
      by_contra hne
      apply hi
      apply hu i
      intro g
      have hh := tensorLeftCoordinate_diagonal b (L g) (χ g) (hb g) i t
      rw [he, map_smul] at hh
      exact (smul_left_injective K hne hh).symm
    simp [hz, Finsupp.single_apply, hi, Ne.symm hi]

/-- A nonzero tensor of simultaneous eigenvalues for operators on its
second factor yields a nonzero simultaneous eigenvector in that factor. -/
theorem tensorFactor_eigenvector_right {G : Type*} (b : Module.Basis I K U)
    (L : G → Module.End K V) (a : G → K) (t : U ⊗[K] V) (ht : t ≠ 0)
    (he : ∀ g, TensorProduct.map LinearMap.id (L g) t = a g • t) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, L g v = a g • v := by
  obtain ⟨i, hi⟩ := tensorLeftCoordinate_detects b t ht
  refine ⟨tensorLeftCoordinate b i t, hi, fun g ↦ ?_⟩
  have hmap (z : U ⊗[K] V) : tensorLeftCoordinate b i (TensorProduct.map LinearMap.id (L g) z) =
      L g (tensorLeftCoordinate b i z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp only [TensorProduct.map_tmul, LinearMap.id_apply, tensorLeftCoordinate_tmul, map_smul]
  have h := hmap t
  rw [he, map_smul] at h
  exact h.symm

/-- The same detection on the first factor of the tensor product. -/
theorem tensorFactor_eigenvector_left {G : Type*} (b : Module.Basis I K V)
    (L : G → Module.End K U) (a : G → K) (t : U ⊗[K] V) (ht : t ≠ 0)
    (he : ∀ g, TensorProduct.map (L g) LinearMap.id t = a g • t) :
    ∃ u : U, u ≠ 0 ∧ ∀ g, L g u = a g • u := by
  let e := TensorProduct.comm K U V
  have hne : e t ≠ 0 := fun h ↦ ht (e.injective (h.trans (map_zero e).symm))
  apply tensorFactor_eigenvector_right b L a (e t) hne
  intro g
  have hmap (z : U ⊗[K] V) : TensorProduct.map LinearMap.id (L g) (e z) =
      e (TensorProduct.map (L g) LinearMap.id z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp only [e, TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [hmap, he, map_smul]

end ClassicalFPP
