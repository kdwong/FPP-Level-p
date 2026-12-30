import AlgebraicFPP.MatrixDualCovariant

/-! A highest-weight intertwiner with a fixed dual coefficient. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "p" => matrixUpperStrictLie (n + 1)
local notation "A" => UniversalEnvelopingAlgebra ℂ p

/-- The matrix tensor intertwiner with a prescribed coefficient
on the highest line. Its values satisfy every homogeneous equation
imposed by a commuting endomorphism on that coefficient. -/
theorem matrix_dual_lift
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule M V] [LieModule ℂ M V] [LieModule.IsIrreducible ℂ M V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule M W] [LieModule ℂ M W]
    [FiniteDimensional ℂ W]
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [LieRingModule M T] [LieModule ℂ M T] [LieModule.IsIrreducible ℂ M T]
    (μ ν : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hν : Antitone ν)
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (u : T) (hu : u ≠ 0)
    (huD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), u⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • u)
    (huE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (w : W) (hw : MatrixWeightRootConditions (toEnd ℂ M W) μ ν w) :
    ∃ (φ : Module.Dual ℂ V) (F : T →ₗ⁅ℂ,M⁆ (Module.Dual ℂ V →ₗ[ℂ] W)),
      φ v = 1 ∧
      (∀ H : matrixDiagonalLie (n+1),
        ⁅(H : M), φ⁆ = -matrixRowWeight (n+1) (fun i ↦ (μ i : ℂ)) H • φ) ∧
      F u φ = w ∧ ∀ B : Module.End ℂ W, (∀ X : M, ∀ y : W, B ⁅X,y⁆ = ⁅X,B y⁆) →
        B w = 0 → ∀ t ψ, B (F t ψ) = 0 := by
  let a : Fin (n + 1) → ℝ := fun i ↦ (μ i : ℝ)
  let m : Fin n → ℕ := fun i ↦ (μ i.castSucc - μ i.succ).toNat
  have ha : Antitone a := by
    intro i j hij
    change (μ j : ℝ) ≤ (μ i : ℝ)
    exact_mod_cast hμ hij
  have hm (i : Fin n) : a i.castSucc - a i.succ = (m i : ℝ) := by
    have hnonneg : 0 ≤ μ i.castSucc - μ i.succ := sub_nonneg.mpr (hμ i.castSucc_lt_succ.le)
    have he : μ i.castSucc - μ i.succ = (m i : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
    change (μ i.castSucc : ℝ) - (μ i.succ : ℝ) = (m i : ℝ)
    exact_mod_cast he
  have hDa (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v := by
    simpa only [a, Complex.ofReal_intCast] using hD H
  obtain ⟨φ₀, hφv, hφ, hgen, hpres⟩ := matrix_positive_dual_presentation a ha m hm v hv hDa hE
  letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
  obtain ⟨e, he⟩ := hpres
  have hφ' (H : matrixDiagonalLie (n+1)) :
      ⁅(H : M), φ₀⁆ = -matrixRowWeight (n+1) (fun i ↦ (μ i : ℂ)) H • φ₀ := by
    simpa only [a,Complex.ofReal_intCast] using hφ H
  obtain ⟨f,hf,hcov,hdiag⟩ := matrix_covariant_with_value μ ν φ₀ hφ' hgen e he w hw
  have hn : f ≠ 0 := fun hz ↦ hw.1 (hf.symm.trans (by rw [hz]; rfl))
  have he' (i j : Fin (n+1)) (hij : i < j) : ⁅single i j (1 : ℂ),f⁆ = 0 := by
    have hx : single i j (1 : ℂ) ∈ p := by
      rw [← matrixUpperStrictBasis_single (n+1) ⟨(j,i),hij⟩]
      exact (matrixUpperStrictBasis (n+1) ⟨(j,i),hij⟩).property
    ext ψ
    simp only [LieHom.lie_apply,hcov _ hx,sub_self,LinearMap.zero_apply]
  obtain ⟨F,hF,_⟩ := matrix_highest_vector_intertwiner ν hν u hu f hn huD huE hdiag he'
  refine ⟨φ₀,F,hφv,hφ',by rw [hF,hf],?_⟩
  intro B hc hz
  let S : LieSubmodule ℂ M T :=
    { carrier := {t | ∀ ψ, B (F t ψ) = 0}
      zero_mem' := by intro ψ; simp
      add_mem' := by
        intro x y hx hy ψ
        simp only [map_add,LinearMap.add_apply,hx ψ,hy ψ,add_zero]
      smul_mem' := by
        intro c x hx ψ
        simp only [map_smul,LinearMap.smul_apply,hx ψ,smul_zero]
      lie_mem := by
        intro X x hx ψ
        rw [F.map_lie,LieHom.lie_apply,map_sub,hc,hx ψ,hx,lie_zero,sub_zero] }
  have hS : u ∈ S := by
    change ∀ ψ, B (F u ψ) = 0
    rw [hF]
    apply SectionFive.annihilates_of_cyclic p φ₀ hgen f hcov B hc
    rw [hf,hz]
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (fun h ↦ hu (by
    rw [h] at hS
    exact hS))
  exact fun t ↦ (show t ∈ S by rw [ht]; trivial)

end SectionFour

end ClassicalFPP
