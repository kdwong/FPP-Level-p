import AlgebraicFPP.RealCompactRho
import AlgebraicFPP.CompactCartanProjection
import AlgebraicFPP.TypeACoroot

/-! The compact coordinate directions are orthogonal. In dimension
four this uses the ambient Killing form, since invariance under the
compact Weyl group alone does not force this conclusion. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

local notation "B₀" => D.weightForm

theorem coordinate_reality (hn : 2 ≤ n ∨ odd = true) (i : Fin n) :
    D.RealOnImaginary (C.x i) := by
  intro T Y hY
  have ht : complexificationConjugation g₀ T.val.val = -T.val.val := by
    rw [hY,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  obtain ⟨a,b,he⟩ := C.double_axis hn i
  have h : ((a.val.toLinear + b.val.toLinear : Module.Dual ℂ D.h) T).im = 0 := by
    rw [LinearMap.add_apply,Complex.add_im]
    change (a.val T).im + (b.val T).im = 0
    rw [Complex.conj_eq_iff_im.mp (D.imaginary_root_real a ht),
      Complex.conj_eq_iff_im.mp (D.imaginary_root_real b ht), add_zero]
  rw [he,map_add,LinearMap.add_apply,Complex.add_im] at h
  unfold x
  linarith

def project (hD : D.HasKillingNorm) : C.fullCartan.h →ₗ[ℂ] D.h :=
  D.projectToCartan C.fullCartan hD (fun T ↦ (C.embed T).property)

theorem project_apply (hD : D.HasKillingNorm) (T : C.fullCartan.h) :
    (C.project hD T).val.val = (1 / 2 : ℂ) • (T.val + θ T.val) := rfl

theorem projected_axis (hD : D.HasKillingNorm) (i : Fin n) :
    (C.x i).comp (C.project hD) = (1 / 2 : ℂ) •
      (C.fullCoordinates.e (.inr (.inl i)) - C.fullCoordinates.e (.inr (.inr i))) := by
  ext T
  let j : J := .inr (.inl i)
  have he : C.phi (C.project hD T).val.val j j = C.q (C.project hD T) i := by
    rw [C.diagonal,Matrix.diagonal_apply_eq]
    rfl
  rw [C.project_apply,map_smul,Matrix.smul_apply,smul_eq_mul,map_add,Matrix.add_apply,
    C.theta] at he
  rw [LinearMap.comp_apply,x,C.axis_eval,← he,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_eq_mul,sub_eq_add_neg]
  rfl

theorem full_orthogonal (hD : D.HasKillingNorm) {i j : Fin n} (h : i ≠ j) :
    C.fullCartan.dualKillingForm ((C.x i).comp (C.project hD)) ((C.x j).comp (C.project hD)) = 0 := by
  let p : J := .inr (.inl i)
  let q : J := .inr (.inr i)
  have hpq : p ≠ q := by simp [p,q]
  obtain ⟨a,ha⟩ := C.fullCoordinates.differences p q hpq
  have hz : C.fullCartan.rootSystem.coroot' a ((C.x j).comp (C.project hD)) = 0 := by
    rw [C.projected_axis,map_smul,map_sub,C.fullCoordinates.coroot a p q hpq ha,
      C.fullCoordinates.coroot a p q hpq ha]
    simp [p,q,h.symm]
  have he := C.fullCartan.dualKillingForm_coroot a ((C.x j).comp (C.project hD))
  change (C.x j).comp (C.project hD) (C.fullCartan.rootSystem.coroot a) = 0 at hz
  rw [hz,zero_mul,eq_comm,mul_eq_zero] at he
  have hh := he.resolve_left (by norm_num)
  rw [C.projected_axis hD i,← show C.fullCartan.rootSystem.root a =
      C.fullCoordinates.e (.inr (.inl i)) - C.fullCoordinates.e (.inr (.inr i)) from ha,
    map_smul,LinearMap.smul_apply,hh,smul_zero]

theorem axes_orthogonal (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    {i j : Fin n} (h : i ≠ j) : B₀ (C.x i) (C.x j) = 0 := by
  let ι : D.h →ₗ[ℂ] C.fullCartan.h :=
    { toFun := C.embed, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨c,hc,hf⟩ := D.restricted_killing_form C.fullCartan ι (C.project hD)
    (fun _ ↦ rfl) (C.project_apply hD) hD
  rw [hf _ _ (C.coordinate_reality hn i) (C.coordinate_reality hn j)]
  change ((c : ℂ) * C.fullCartan.dualKillingForm ((C.x i).comp (C.project hD))
    ((C.x j).comp (C.project hD))).re = 0
  rw [C.full_orthogonal hD h,mul_zero,Complex.zero_re]


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
