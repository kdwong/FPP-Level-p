import ClassicalFPP.OppositePrimitiveCentralExclusion

/-! The central character of an opposite-nilradical invariant class. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- If an endomorphism acts on a class by a scalar, every polynomial in the
endomorphism acts on that class by the corresponding value of the polynomial. -/
theorem polynomial_on_class (W : Submodule ℂ M) (A : Module.End ℂ M)
    (hA : ∀ w ∈ W, A w ∈ W) (v : M) (c : ℂ) (hv : c • v - A v ∈ W)
    (p : Polynomial ℂ) :
    p.eval c • v - (Polynomial.aeval A p) v ∈ W := by
  have pow (n : ℕ) : c ^ n • v - (A ^ n) v ∈ W := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := W.add_mem (W.smul_mem (c ^ n) hv) (hA _ ih)
      rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at h
      rw [pow_succ, pow_succ' A, Module.End.mul_apply]
      exact h
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, LinearMap.add_apply, add_smul]
    convert W.add_mem hp hq using 1
    abel
  | monomial n b =>
    rw [Polynomial.eval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, mul_smul, ← smul_sub]
    exact W.smul_mem b (pow n)

namespace ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ

private theorem levi_lift_eq (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (u : U Q.l) :
    lift (ρ.comp Q.l.incl) u = lift ρ (inc Q.l.incl u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]
  | mul u v hu hv => rw [map_mul, hu, hv, map_mul, map_mul]

private theorem stable_enveloping (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (W : Submodule ℂ M)
    (hW : ∀ x : (ℂ ⊗[ℝ] g₀), ∀ v ∈ W, ρ x v ∈ W)
    (u : U 𝔤) (v : M) (hv : v ∈ W) : lift ρ u v ∈ W := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hW x v hv
  | algebraMap c =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem c hv
  | add u v hu hv' =>
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hu _ hv) (hv' _ hv)
  | mul u v hu hv' =>
    rw [map_mul, Module.End.mul_apply]
    exact hu _ (hv' _ hv)

/-- The Levi projection of a central element has the prescribed scalar
action on any class annihilated by the opposite nilradical. The same holds
for all polynomials in the projected element. -/
theorem centralProjection_on_class
    (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (W : Submodule ℂ M)
    (hW : ∀ x : (ℂ ⊗[ℝ] g₀), ∀ v ∈ W, ρ x v ∈ W)
    (χ : Z (U 𝔤) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter ρ χ) (v : M)
    (hv : ∀ x : Q.oppositeRadical, ρ (x : 𝔤) v ∈ W)
    (z : Z (U 𝔤)) (p : Polynomial ℂ) :
    p.eval (χ z) • v -
      (Polynomial.aeval (lift (ρ.comp Q.l.incl) (ParabolicPBW.centralProjection Q z).val) p) v ∈ W := by
  rw [Q.levi_lift_eq]
  refine polynomial_on_class W _ (stable_enveloping ρ W hW _) v _ ?_ p
  have hkill (a : U 𝔤) (ha : a ∈ ParabolicPBW.oppositeRadicalLeftIdeal Q) :
      lift ρ a v ∈ W := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, w, rfl⟩
      rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact stable_enveloping ρ W hW w _ (hv x)
    · rw [map_zero, LinearMap.zero_apply]
      exact W.zero_mem
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem ha hb
    · intro c a _ ha
      rw [map_smul, LinearMap.smul_apply]
      exact W.smul_mem c ha
  have h := hkill _ (ParabolicPBW.central_projection_opposite_congruence Q z)
  rw [map_sub, LinearMap.sub_apply, hχ z v] at h
  exact h

/-- Every Levi central operator preserves the eigenspaces of the grading. -/
theorem grading_central_polynomial
    (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (u : Z (U Q.l)) (p : Polynomial ℂ)
    (z : ℂ) (v : M) (hv : ρ (Q.grading : 𝔤) v = z • v) :
    let a := Polynomial.aeval (lift (ρ.comp Q.l.incl) u.val) p
    ρ (Q.grading : 𝔤) (a v) = z • a v := by
  let F := lift (ρ.comp Q.l.incl)
  let H := ι Q.gradingInLevi
  have hc : F H * F u.val = F u.val * F H := by
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp u.property H]
  have hF : F H = ρ (Q.grading : 𝔤) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ (ρ.comp Q.l.incl) Q.gradingInLevi
  rw [hF] at hc
  exact (endomorphism_aeval_intertwines (ρ (Q.grading : 𝔤)) (F u.val) (F u.val)
    (fun x ↦ LinearMap.congr_fun hc x) p v).trans (by rw [hv, map_smul])

end ProperThetaStableParabolic
end ClassicalFPP
