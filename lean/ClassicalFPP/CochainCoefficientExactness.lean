import SharedGK.Modules.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

variable {N U V W : Type*}
  [AddCommGroup N] [Module ℂ N]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Alternating cochains preserve coefficient exactness at the middle term. -/
theorem cochainPostcompose_exact (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (h : Function.Exact i p) (n : ℕ) :
    Function.Exact (i.compAlternatingMapₗ ℂ (M := N) (ι := Fin n))
      (p.compAlternatingMapₗ ℂ (M := N) (ι := Fin n)) := by
  intro f
  constructor
  · intro hf
    let e := LinearEquiv.ofInjective i hi
    let g := f.codRestrict i.range (fun v ↦ (h (f v)).mp (AlternatingMap.congr_fun hf v))
    refine ⟨e.symm.toLinearMap.compAlternatingMap g, ?_⟩
    apply AlternatingMap.ext
    intro v
    change i (e.symm (g v)) = f v
    exact congrArg Subtype.val (e.apply_symm_apply (g v))
  · rintro ⟨g, rfl⟩
    apply AlternatingMap.ext
    intro v
    change p (i (g v)) = 0
    exact (h (i (g v))).mpr ⟨g v, rfl⟩

/-- Alternating cochains preserve surjectivity on the coefficients. -/
theorem cochainPostcompose_surjective (p : V →ₗ[ℂ] W)
    (hp : Function.Surjective p) (n : ℕ) :
    Function.Surjective (p.compAlternatingMapₗ ℂ (M := N) (ι := Fin n)) := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  intro f
  refine ⟨s.compAlternatingMap f, ?_⟩
  apply AlternatingMap.ext
  intro v
  exact LinearMap.congr_fun hs (f v)

end ClassicalFPP.LieCochain
