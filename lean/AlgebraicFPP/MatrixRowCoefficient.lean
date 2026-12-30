import AlgebraicFPP.MatrixDualLift

/-! The matrix tensor rule with its highest coefficient and commuting actions. -/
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

/-- Matrix form of the specified-coefficient tensor rule. The first
identity expresses covariance on the dual, and the last is the
annihilation condition needed for a commuting second row. -/
theorem matrix_row_coefficient
    {U W T : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ U) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : M →ₗ⁅ℂ⁆ Module.End ℂ T)
    (μ ν : Fin (n+1) → ℤ) (hμ : Antitone μ) (hν : Antitone ν)
    (hρ : MatrixActionIrreducible ρ) (hτ : MatrixActionIrreducible τ)
    (hρweight : MatrixActionHasHighestWeight ρ μ) (hτweight : MatrixActionHasHighestWeight τ ν)
    (w : W) (hw : MatrixWeightRootConditions σ μ ν w) :
    ∃ (u : U) (v : T) (φ : Module.Dual ℂ U) (F : T →ₗ[ℂ] Module.Dual ℂ U →ₗ[ℂ] W),
      φ u = 1 ∧ F v φ = w ∧
      (∀ (a : Fin (n+1) → ℂ) y, φ (ρ (diagonal a) y) = (∑ i, (μ i : ℂ) * a i) * φ y) ∧
      (∀ X t ψ, F (τ X t) ψ = σ X (F t ψ) + F t (ψ.comp (ρ X))) ∧
      ∀ B : Module.End ℂ W, (∀ X y, B (σ X y) = σ X (B y)) →
        B w = 0 → ∀ t ψ, B (F t ψ) = 0 := by
  letI : LieRingModule M U := LieRingModule.compLieHom U ρ
  letI : LieModule ℂ M U := LieModule.compLieHom U ρ
  letI : LieRingModule M W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ M W := LieModule.compLieHom W σ
  letI : LieRingModule M T := LieRingModule.compLieHom T τ
  letI : LieModule ℂ M T := LieModule.compLieHom T τ
  letI : LieModule.IsIrreducible ℂ M U :=
    matrixActionIrreducible_lie ρ hρ
  letI : LieModule.IsIrreducible ℂ M T :=
    matrixActionIrreducible_lie τ hτ
  obtain ⟨u, hu, huD, huE⟩ := hρweight
  obtain ⟨v, hv, hvD, hvE⟩ := hτweight
  have huD' (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), u⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • u := by
    have h := huD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hvD' (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), v⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • v := by
    have h := hvD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hσ : toEnd ℂ M W = σ := by
    ext X x
    rfl
  obtain ⟨φ,F,hφ,hwt,hF,hc⟩ := matrix_dual_lift μ ν hμ hν u hu huD' huE v hv hvD' hvE w
    (hσ.symm ▸ hw)
  refine ⟨u,v,φ,F.toLinearMap,hφ,hF,?_,?_,hc⟩
  · intro a y
    let H : matrixDiagonalLie (n + 1) := ⟨diagonal a,isDiag_diagonal a⟩
    have he := LinearMap.congr_fun (hwt H) y
    rw [Module.Dual.lie_apply,LinearMap.smul_apply,neg_smul,neg_inj] at he
    have hrow : matrixRowWeight (n+1) (fun i ↦ (μ i : ℂ)) H =
        ∑ i, (μ i : ℂ) * a i := by
      change (∑ i, (μ i : ℂ) * diagonal a i i) = _
      simp only [diagonal_apply_eq]
    rw [hrow] at he
    exact he
  intro X t ψ
  have hψ : ⁅X,ψ⁆ = -(ψ.comp (ρ X)) := by
    ext y
    rw [Module.Dual.lie_apply]
    rfl
  change F ⁅X,t⁆ ψ = _
  rw [F.map_lie,LieHom.lie_apply,hψ,map_neg,sub_neg_eq_add]
  rfl

end SectionFour

end ClassicalFPP
