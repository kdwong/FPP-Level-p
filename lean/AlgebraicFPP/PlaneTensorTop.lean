import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTopFunctional

/-! Contraction on the highest line of the first tensor factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven
namespace LeadingTerm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {M E : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]

def coefficient (f : Dual ℂ M) : M ⊗[ℂ] E →ₗ[ℂ] E :=
  (TensorProduct.lid ℂ E).toLinearMap.comp (f.rTensor E)

@[simp] theorem on_pure (f : Dual ℂ M) (m : M) (e : E) :
    coefficient f (m ⊗ₜ[ℂ] e) = f m • e := rfl

def project (v : M ⊗[ℂ] E) : Dual ℂ M →ₗ[ℂ] E where
  toFun f := coefficient f v
  map_add' f g := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [add_smul]
    | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]; abel
  map_smul' c f := by
    simp only [RingHom.id_apply]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [smul_smul]
    | add a b ha hb => rw [map_add,ha,hb,map_add,smul_add]

theorem total [FiniteDimensional ℂ M] {v : M ⊗[ℂ] E} (ht : ∀ f, coefficient f v = 0) :
    v = 0 := by
  let e := Module.finBasis ℂ M
  have h : ∑ i, e i ⊗ₜ[ℂ] coefficient (e.coord i) v = v := by
    clear ht
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have he := congrArg (fun w : M ↦ w ⊗ₜ[ℂ] y) (e.sum_repr x)
      rw [TensorProduct.sum_tmul] at he
      simpa only [on_pure, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Basis.coord_apply] using he
    | add a b ha hb =>
      simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,ha,hb]
  exact h.symm.trans (by simp [ht])

def act (X : End ℂ M) (Y : End ℂ E) : End ℂ (M ⊗[ℂ] E) :=
  X.rTensor E + Y.lTensor M

theorem act_apply (X : End ℂ M) (Y : End ℂ E) (v : M ⊗[ℂ] E)
    (f : Dual ℂ M) :
    coefficient f (act X Y v) = coefficient (f.comp X) v + Y (coefficient f v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [act]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,map_add]; abel

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {d : L →ₗ⁅ℂ⁆ End ℂ M} {h : LieSubalgebra ℂ L} [LieRing.IsNilpotent h]
    {H : h} {μ ν : Dual ℂ h} {φ : Dual ℂ M} {v : M ⊗[ℂ] E}
    (ρ : L → End ℂ E) (hf : TopFunctional d h H μ φ)
include hf in
theorem nonzero [FiniteDimensional ℂ M] (hv : v ≠ 0)
    (hN : ∀ X : positiveRootSubalgebra h H, act (d X) (ρ X) v = 0) :
    coefficient φ v ≠ 0 := by
  intro hz
  have he : (project v).ker = ⊤ := by
    refine hf.generate _ hz ?_
    intro Y f hy
    have he := act_apply (d Y) (ρ Y) v f
    change coefficient f v = 0 at hy
    rw [hN,map_zero,hy,map_zero,add_zero] at he
    exact he.symm
  exact hv (total fun f ↦ show f ∈ (project v).ker by rw [he]; exact Submodule.mem_top)

include hf in
theorem weight
    (hH : ∀ X : h, act (d X) (ρ X) v = (μ X+ν X) • v) (X : h) :
    ρ X (coefficient φ v) = ν X • coefficient φ v := by
  have he := act_apply (d X) (ρ X) v φ
  have hw : φ.comp (d X) = μ X • φ := LinearMap.ext (hf.weight X)
  have hs : coefficient (μ X • φ) v = μ X • coefficient φ v := (project v).map_smul _ _
  rw [hH,map_smul,add_smul,hw,hs] at he
  exact (add_left_cancel he).symm

include hf in
theorem lower (Y : positiveRootSubalgebra h (-H)) :
    coefficient φ (act (d Y) (ρ Y) v) = ρ Y (coefficient φ v) := by
  have he : φ.comp (d Y) = 0 := LinearMap.ext (hf.lower Y)
  rw [act_apply,he,show coefficient (0 : Dual ℂ M) v = 0 from (project v).map_zero,zero_add]

#print axioms nonzero
end LeadingTerm
end ClassicalFPP.SectionSeven
