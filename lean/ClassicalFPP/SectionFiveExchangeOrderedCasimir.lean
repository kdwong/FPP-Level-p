import ClassicalFPP.SectionFiveExchangePlaneReordering
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Module

/-! Invariance of the exchange Casimir under a permutation of the planes. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {T : Type*} [AddCommGroup T] [Module ℂ T]

def exchangeCasimirOfAction (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T) : Module.End ℂ T :=
  letI := LieRingModule.compLieHom T ρ
  letI := LieModule.compLieHom T ρ
  exchangeCompactCasimir

theorem exchangeCasimir_reorder (R : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T)
    (π : Equiv.Perm (Fin 2)) :
    exchangeCasimirOfAction (R.comp (symplecticCoordinateLieEquiv π).symm.toLieHom) =
      exchangeCasimirOfAction R := by
  let Rordered := R.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
  change exchangeCasimirOfAction Rordered = exchangeCasimirOfAction R
  rcases exchangePlanePerm_cases π with h | h
  · have he (X : exchangeLie) : (symplecticCoordinateLieEquiv π).symm X = X := by
      rw [h]
      apply (symplecticCoordinateLieEquiv (Equiv.refl (Fin 2))).injective
      simp only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
      apply Subtype.ext
      ext (i | i) (j | j) <;> rfl
    apply congrArg exchangeCasimirOfAction
    ext X u
    change R ((symplecticCoordinateLieEquiv π).symm X) u = R X u
    rw [he]
  · let D := symplecticCoordinateLieEquiv (Equiv.swap (0 : Fin 2) 1)
    have hD : symplecticCoordinateLieEquiv π = D := congrArg symplecticCoordinateLieEquiv h
    let σ := Equiv.swap (0 : Fin 2) 1
    let e := Equiv.sumCongr σ σ
    have hunit (i j : ExchangeIndex) :
        symplecticCoordinateReindex σ (Matrix.single i j (1 : ℂ)) =
          Matrix.single (e i) (e j) 1 :=
      Matrix.submatrix_single_equiv e.symm e.symm i j 1
    have hCartan (u v : ℂ) : D.symm (exchangeH u v) = exchangeH v u := by
      apply D.injective
      simp only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
      apply Subtype.ext
      change (exchangeH u v).val = symplecticCoordinateReindex σ (exchangeH v u).val
      rw [exchangeH_matrix, exchangeH_matrix]
      simp only [map_add, map_smul, map_sub, hunit]
      <;> simp [e, σ, add_comm]
    have hRoots : D.symm (exchangeE 0) = exchangeF 0 ∧
        D.symm (exchangeF 0) = exchangeE 0 ∧
        D.symm (exchangeE 1) = exchangeE 3 ∧
        D.symm (exchangeF 1) = exchangeF 3 ∧
        D.symm (exchangeE 2) = exchangeE 2 ∧
        D.symm (exchangeF 2) = exchangeF 2 ∧
        D.symm (exchangeE 3) = exchangeE 1 ∧
        D.symm (exchangeF 3) = exchangeF 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        apply D.injective
        simp only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
        apply Subtype.ext
        rw [show D = symplecticCoordinateLieEquiv σ from rfl, symplecticCoordinateLieEquiv_val]
        simp only [exchangeE, exchangeF, exchangePositiveRoot, Matrix.transpose_single,
          Matrix.transpose_sub, Matrix.transpose_add, map_add, map_sub, hunit]
        <;> simp [e, σ, add_comm]
    obtain ⟨hE₀, hF₀, hE₁, hF₁, hE₂, hF₂, hE₃, hF₃⟩ := hRoots
    let pair (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T) (i : Fin 4) :=
      ρ (exchangeE i) * ρ (exchangeF i) + ρ (exchangeF i) * ρ (exchangeE i)
    have hc (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T) :
        exchangeCasimirOfAction ρ = (1 / 2 : ℂ) • (ρ (exchangeH 1 0) ^ 2 + ρ (exchangeH 0 1) ^ 2) +
          (1 / 2 : ℂ) • pair ρ 0 + pair ρ 1 + (1 / 2 : ℂ) • pair ρ 2 + pair ρ 3 := rfl
    simp only [hc, pair, Rordered, LieHom.comp_apply, LieEquiv.coe_toLieHom, hD,
      hCartan, hE₀, hF₀, hE₁, hF₁, hE₂, hF₂, hE₃, hF₃]
    module

local notation "P₂" => exchangeNoncompact (Fin 2)

/-- Simultaneous reordering of the two planes transports the intertwiner.
The projected trace acquires the sign of the permutation. -/
theorem exchangeReorderTensor
    {U Z W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup W] [Module ℂ W]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (π : Equiv.Perm (Fin 2)) (ι : U →ₗ⁅ℂ,exchangeLie⁆ (P₂ ⊗[ℂ] T))
    (F : T →ₗ[ℂ] Z) (p : Z →ₗ[ℂ] W) (Φ : T →ₗ[ℂ] W) (hΦ : ∀ t, Φ t = p (F t)) :
    let D := (symplecticCoordinateLieEquiv π).symm.toLieHom
    let R := (LieModule.toEnd ℂ exchangeLie T).comp D
    let S := (LieModule.toEnd ℂ exchangeLie U).comp D
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U S
    letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U S
    ∃ (J : U →ₗ⁅ℂ,exchangeLie⁆ (P₂ ⊗[ℂ] T)) (ε : ℂ), ε ≠ 0 ∧
      ∀ u, p (exchangeTraceCoefficient F (J u)) = ε • exchangeTraceCoefficient Φ (ι u) := by
  let j := ι.toLinearMap
  let A := LieModule.toEnd ℂ exchangeLie (P₂ ⊗[ℂ] T)
  let B := LieModule.toEnd ℂ exchangeLie T
  let P := TensorProduct.map (exchangePlaneReorder π) (LinearMap.id : T →ₗ[ℂ] T)
  obtain ⟨ε, hε, htr⟩ := exchangePlaneReorder_trace π
  have hp (w : P₂ ⊗[ℂ] T) :
      p (exchangeTraceCoefficient F (P w)) = ε • exchangeTraceCoefficient Φ w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add u v hu hv => simp only [map_add, hu, hv, smul_add]
    | tmul Y t =>
      simp only [P, TensorProduct.map_tmul, LinearMap.id_apply, exchangeTraceCoefficient_tmul,
        map_smul, htr, hΦ, smul_eq_mul, mul_smul]
  intro D R S
  have hi (X : exchangeLie) (u : U) : ι (S X u) = A (D X) (ι u) := ι.map_lie (D X) u
  have ht (X : exchangeLie) (Y : P₂) (t : T) :
      A (D X) (Y ⊗ₜ[ℂ] t) = ⁅D X, Y⁆ ⊗ₜ[ℂ] t + Y ⊗ₜ[ℂ] B (D X) t :=
    TensorProduct.LieModule.lie_tmul_right (D X) Y t
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
  letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U S
  letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U S
  have hP (X : exchangeLie) (w : P₂ ⊗[ℂ] T) : P (A (D X) w) = ⁅X, P w⁆ := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, lie_zero]
    | add y z hy hz => simp only [map_add, hy, hz, lie_add]
    | tmul Y t =>
      have he : symplecticCoordinateLieEquiv π (D X) = X := LieEquiv.apply_symm_apply _ _
      rw [ht, map_add]
      simp only [P, TensorProduct.map_tmul, LinearMap.id_apply, exchangePlaneReorder_lie, he,
        TensorProduct.LieModule.lie_tmul_right] <;> rfl
  let J : U →ₗ⁅ℂ,exchangeLie⁆ (P₂ ⊗[ℂ] T) :=
    { P.comp j with
      map_lie' := by
        intro X u
        change P (j (S X u)) = ⁅X, P (j u)⁆
        exact (congrArg P (hi X u)).trans (hP X (j u)) }
  exact ⟨J, ε, hε, fun u ↦ hp (ι u)⟩

end ClassicalFPP.SectionFive
