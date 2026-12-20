import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.DiagonalWeightSubmodule

noncomputable section

open LieAlgebra LieModule TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : IsLieAbelian ℂ :=
  ⟨fun x y ↦ by simp [Ring.lie_def, mul_comm]⟩

local notation "B" => DiagonalLaurentCoordinate (Fin 1)

/-- Invariance under the Laurent tangent in one dimension is
equivalent to invariance under the algebraic circle. The assertion
holds for any finite-dimensional rational representation. -/
theorem lieStable_atLaurentOne {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ B V) (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, LinearMap.tensorComponent (diagonalLaurentExponent 0) (c.coact v) ∈ U)
    (z : ℂˣ) (v : V) (hv : v ∈ U) :
    atPoint (SectionFour.diagonalLaurentEvaluation 1 (fun _ ↦ z)) c v ∈ U := by
  let D : Module.End ℂ V := (LinearMap.tensorComponent (diagonalLaurentExponent 0)).comp c.coact
  let d : ℂ →ₗ⁅ℂ⁆ Module.End ℂ V :=
    { toLinearMap := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight D
      map_lie' := fun {x y} ↦ by
        change (x * y - y * x) • D = ⁅x • D,y • D⁆
        simp [mul_comm x y] }
  letI : LieRingModule ℂ V := LieRingModule.compLieHom V d
  letI : LieModule ℂ ℂ V := LieModule.compLieHom V d
  let W : LieSubmodule ℂ ℂ V :=
    { U with lie_mem := fun {x} {v} hv ↦ U.smul_mem x (hU v hv) }
  let ω (q : ℤ) (a : ℂ) := a * (q : ℂ)
  have hspan : (⨆ q, weightSpace V (ω q)) = ⊤ := by
    let S := (⨆ q, weightSpace V (ω q)).toSubmodule
    by_contra h
    have hS : S ≠ ⊤ := fun he ↦ h (LieSubmodule.toSubmodule_injective he)
    have hf : S.mkQ ≠ 0 := fun he ↦ hS (S.ker_mkQ ▸ LinearMap.ker_eq_top.mpr he)
    obtain ⟨β,w,hw,hco⟩ := diagonalLaurent_detects_weight c S.mkQ hf
    apply hw
    apply Submodule.Quotient.mk_eq_zero S |>.mpr
    change w ∈ (⨆ q, weightSpace V (ω q)).toSubmodule
    rw [LieSubmodule.iSup_toSubmodule]
    apply le_iSup (fun q ↦ (weightSpace V (ω q)).toSubmodule) (β 0)
    apply (mem_weightSpace _ _).mpr
    intro a
    change a • LinearMap.tensorComponent (diagonalLaurentExponent 0) (c.coact w) = ω (β 0) a • w
    rw [hco, LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial, smul_smul]
  let f := atPoint (SectionFour.diagonalLaurentEvaluation 1 (fun _ ↦ z)) c
  suffices h : W.toSubmodule ≤ U.comap f from h hv
  conv_lhs => rw [lieSubmodule_eq_iSup_inf_weightSpace ω hspan W, LieSubmodule.iSup_toSubmodule]
  apply iSup_le
  intro q u hu
  let β : Fin 1 → ℤ := fun _ ↦ q
  have he : ∀ j : Fin 1,
      LinearMap.tensorComponent (diagonalLaurentExponent j) (c.coact u) = (β j : ℂ) • u := by
    intro j
    have h := (mem_weightSpace _ _).mp hu.2 (1 : ℂ)
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (1 : ℂ) • (LinearMap.tensorComponent (diagonalLaurentExponent 0) (c.coact u)) =
      (1 * (q : ℂ)) • u at h
    simpa only [one_smul, one_mul, β] using h
  have hco := diagonalLaurent_coact_of_eigen c β u he
  change LinearMap.tensorComponent (SectionFour.diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap
    (c.coact u) ∈ U
  rw [hco, LinearMap.tensorComponent_tmul]
  exact U.smul_mem _ hu.1

end ClassicalFPP
