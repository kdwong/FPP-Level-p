import ClassicalFPP.SectionFiveTensorHighest

/-! Highest tensors with their specified contragredient coefficients. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFive

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup E] [Module ℂ E]
  [LieRingModule g M] [LieModule ℂ g M] [LieRingModule g E] [LieModule ℂ g E]

/-- The inverse tensor--dual correspondence retains the entire prescribed
coefficient map, as well as the highest-weight equations. -/
theorem tensorDualHom_symm_highestWeight
    (h n : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h)
    (f : Module.Dual ℂ M →ₗ[ℂ] E) (hf : f ≠ 0)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hχ : ∀ H : h, ∀ φ, ⁅(H : g), f φ⁆ - f ⁅(H : g), φ⁆ = χ H • f φ) :
    Langlands.RealCoveringGroups.IsHighestWeightVector h n χ
      ((tensorDualHomLieEquiv (g := g) (M := M) (E := E)).symm f) := by
  let e := tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let t := e.symm f
  change Langlands.RealCoveringGroups.IsHighestWeightVector h n χ t
  have ht : e t = f := e.apply_symm_apply f
  refine ⟨?_, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro hz
    apply hf
    rw [← ht, hz, map_zero]
  · intro H
    change ⁅(H : g), t⁆ = χ H • t
    apply e.injective
    have he : e ⁅(H : g), t⁆ = ⁅(H : g), e t⁆ := e.toLieModuleHom.map_lie _ _
    rw [he, map_smul, ht]
    exact LinearMap.ext (hχ H)
  · intro X hX
    apply e.injective
    have he : e ⁅X, t⁆ = ⁅X, e t⁆ := e.toLieModuleHom.map_lie _ _
    rw [he, ht, map_zero]
    ext φ
    simp only [LieHom.lie_apply, hn X hX φ, sub_self, LinearMap.zero_apply]

/-- The Cartan relation of a positive-root covariant map follows from its
value on a cyclic lowest vector. -/
theorem cyclic_covariant_map_weight
    (h n : LieSubalgebra ℂ g) (κ ν : Module.Dual ℂ h) (φ₀ : Module.Dual ℂ M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (hnorm : ∀ H : h, ∀ X ∈ n, ⁅(H : g), X⁆ ∈ n)
    (f : Module.Dual ℂ M →ₗ[ℂ] E)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hκ : ∀ H : h, ⁅(H : g), φ₀⁆ = κ H • φ₀)
    (hν : ∀ H : h, ⁅(H : g), f φ₀⁆ = ν H • f φ₀) :
    ∀ H : h, ∀ φ, ⁅(H : g), f φ⁆ - f ⁅(H : g), φ⁆ = (ν - κ) H • f φ := by
  have hfN (X : g) (hX : X ∈ n) : ⁅X, f⁆ = 0 := by
    ext φ
    simp only [LieHom.lie_apply, hn X hX φ, sub_self, LinearMap.zero_apply]
  intro H φ
  let q : Module.Dual ℂ M →ₗ[ℂ] E := ⁅(H : g), f⁆ - (ν - κ) H • f
  have hq : ∀ X ∈ n, ⁅X, q⁆ = 0 := by
    intro X hX
    have hb : ⁅X, (H : g)⁆ ∈ n := by
      rw [← lie_skew]
      exact n.neg_mem (hnorm H X hX)
    change ⁅X, ⁅(H : g), f⁆ - (ν - κ) H • f⁆ = 0
    rw [lie_sub, lie_smul, leibniz_lie, hfN X hX, hfN _ hb]
    simp
  have hq₀ : q φ₀ = 0 := by
    simp only [q, LinearMap.sub_apply, LinearMap.smul_apply, LieHom.lie_apply,
      hκ, map_smul, hν, sub_smul, sub_self]
  have hz := covariant_map_zero_of_cyclic n φ₀ hgen q hq₀ hq
  have he := LinearMap.congr_fun hz φ
  change (⁅(H : g), f φ⁆ - f ⁅(H : g), φ⁆) - (ν - κ) H • f φ = 0 at he
  exact sub_eq_zero.mp he

/-- In particular the highest tensor has exactly the prescribed nonzero
coefficient on the cyclic lowest dual vector. -/
theorem exists_tensor_highestWeight_with_coefficient
    (h n : LieSubalgebra ℂ g) (κ ν : Module.Dual ℂ h) (φ₀ : Module.Dual ℂ M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (hnorm : ∀ H : h, ∀ X ∈ n, ⁅(H : g), X⁆ ∈ n)
    (f : Module.Dual ℂ M →ₗ[ℂ] E) (hv : f φ₀ ≠ 0)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hκ : ∀ H : h, ⁅(H : g), φ₀⁆ = κ H • φ₀)
    (hν : ∀ H : h, ⁅(H : g), f φ₀⁆ = ν H • f φ₀) :
    ∃ t : M ⊗[ℂ] E,
      Langlands.RealCoveringGroups.IsHighestWeightVector h n (ν - κ) t ∧
        tensorDualHomLinearEquiv M E t = f := by
  refine ⟨(tensorDualHomLieEquiv (g := g) (M := M) (E := E)).symm f, ?_, ?_⟩
  · exact tensorDualHom_symm_highestWeight h n (ν - κ) f
      (fun hz ↦ hv (by rw [hz]; rfl)) hn
      (cyclic_covariant_map_weight h n κ ν φ₀ hgen hnorm f hn hκ hν)
  · exact (tensorDualHomLieEquiv (g := g) (M := M) (E := E)).apply_symm_apply f

end ClassicalFPP.SectionFive
