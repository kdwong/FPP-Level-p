import AlgebraicFPP.RegularSection

/-! Restriction of homogeneous invariants to the real points of a regular complex section. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct Classical
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  {ι : Type*} [Fintype ι] (φ : (ι → ℂ) →ₗ[ℂ] g) {n : ℕ}

/-- A homogeneous polynomial on the section is determined by its values
on the real span of any complex basis of the parameter space. -/
theorem diagonal_zero_of_real (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (h : ∀ x : ι → ℝ, diagonalValue f (φ (fun i ↦ (x i:ℂ))) = 0)
    (y : ι → ℂ) : diagonalValue f (φ y) = 0 := by
  let α : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) :=
    { toFun := fun x i ↦ (x i : ℂ)
      map_add' := by intros; ext i : 1; simp
      map_smul' := by intros; ext i : 1; simp [Complex.real_smul] }
  let L := (LinearMap.range α).restrictScalars ℤ
  have hb (i : ι) : Pi.basisFun ℂ ι i ∈ L := by
    refine ⟨Pi.single i (1:ℝ),?_⟩
    funext j
    change (((Pi.single i 1 : ι → ℝ) j) : ℂ) = Pi.basisFun ℂ ι i j
    by_cases he : j = i <;> simp [Pi.basisFun_apply,Pi.single_apply,he]
  obtain ⟨A,hA,_⟩ := existsUnique_symmetricPower_map φ n
  have hp : Submodule.span ℂ {s : Sym[ℂ]^n (ι → ℂ) | ∃ v ∈ L,
      s = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v)} ≤ LinearMap.ker (f.comp A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,⟨x,rfl⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.comp_apply,hA]
    exact h x
  rw [span_symmetricPower_diagonal_of_integer_submodule L (Pi.basisFun ℂ ι) hb n] at hp
  have hy := LinearMap.mem_ker.mp (hp (Submodule.mem_top
    (x := SymmetricPower.tprod ℂ (fun _ : Fin n ↦ y))))
  rw [LinearMap.comp_apply,hA] at hy
  exact hy

variable (j : k →ₗ⁅ℂ⁆ g) (p : Submodule ℂ g)
  (hp : ∀ y, φ y ∈ p) (hs : ∀ Y : k, ∀ X ∈ p, ⁅j Y,X⁆ ∈ p)
  (w : ι → ℂ) (hr : ∀ X ∈ p, ∃ y, ∃ A : k, X = φ y + ⁅j A,φ w⁆)

include hp hs hr in
theorem invariant_zero_of_real (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (hf : ∀ A, InvariantAt f (j A))
    (h : ∀ x : ι → ℝ, diagonalValue f (φ (fun i ↦ (x i:ℂ))) = 0) :
    ∀ Y ∈ p, diagonalValue f Y = 0 := by
  have he := diagonal_eq_of_regular_section j p φ hp hs w hr 0 f
    (fun _ _ ↦ by simp) hf (fun y ↦ (diagonal_zero_of_real φ f h y).trans (by
      simp [diagonalValue]))
  exact fun Y hY ↦ he Y hY

end ClassicalFPP.ABPTV
