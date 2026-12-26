import ClassicalFPP.RationalCochainAction
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {N D V : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]

local notation "E" => fun n ↦ ⋀[ℂ]^n N
local notation "Eᵛ" => fun n ↦ Module.Dual ℂ (E n)

private local instance (n : ℕ) : FiniteDimensional ℂ (E n) :=
  Module.Finite.of_basis ((Module.finBasis ℂ N).exteriorPower n)

private def cochainDualTensorEquiv (n : ℕ) :
    Eᵛ n ⊗[ℂ] V ≃ₗ[ℂ] Cochain N V n :=
  (dualTensorHomEquiv ℂ (E n) V).trans exteriorPower.alternatingMapLinearEquiv.symm

private theorem cochainDualTensorEquiv_tmul (n : ℕ) (f : Eᵛ n) (v : V) (x : Fin n → N) :
    cochainDualTensorEquiv n (f ⊗ₜ[ℂ] v) x = f (exteriorPower.ιMulti ℂ n x) • v := by
  change (exteriorPower.alternatingMapLinearEquiv.symm
    (dualTensorHomEquiv ℂ (E n) V (f ⊗ₜ[ℂ] v))) x = _
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply]
  exact dualTensorHom_apply f (exteriorPower.ιMulti ℂ n x) v

/-- The tensor of a vector with an alternating cochain is the alternating
cochain obtained by tensoring each value with that vector. -/
def tensorCochainEval (n : ℕ) : D ⊗[ℂ] Cochain N V n ≃ₗ[ℂ] Cochain N (D ⊗[ℂ] V) n :=
  (TensorProduct.congr (LinearEquiv.refl ℂ D) (cochainDualTensorEquiv n).symm).trans
    ((TensorProduct.assoc ℂ D (Eᵛ n) V).symm.trans
      ((TensorProduct.congr (TensorProduct.comm ℂ D (Eᵛ n)) (LinearEquiv.refl ℂ V)).trans
        ((TensorProduct.assoc ℂ (Eᵛ n) D V).trans (cochainDualTensorEquiv n))))

theorem tensorCochainEval_tmul (n : ℕ) (d : D) (f : Cochain N V n) (x : Fin n → N) :
    tensorCochainEval n (d ⊗ₜ[ℂ] f) x = d ⊗ₜ[ℂ] f x := by
  obtain ⟨z, rfl⟩ := (cochainDualTensorEquiv n).surjective f
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add, TensorProduct.tmul_add, AlternatingMap.add_apply, hz, hw]
  | tmul f v =>
    simp only [tensorCochainEval, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, TensorProduct.assoc_symm_tmul,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, cochainDualTensorEquiv_tmul]
    exact (TensorProduct.tmul_smul (f (exteriorPower.ιMulti ℂ n x)) d v).symm

/-- Tensoring coefficients with a trivial nilradical module commutes with
the Chevalley--Eilenberg differential. -/
theorem tensorCochainEval_d
    (ρ : N →ₗ[ℂ] Module.End ℂ V) (b : N →ₗ[ℂ] N →ₗ[ℂ] N)
    (hb : ∀ x y, b y x = -b x y) (n : ℕ) :
    let ρ' : N →ₗ[ℂ] Module.End ℂ (D ⊗[ℂ] V) := (LinearMap.lTensorHom D).comp ρ
    (tensorCochainEval (D := D) (n+1)).toLinearMap.comp
      ((differential ρ b n).lTensor D) =
      (differential ρ' b n).comp (tensorCochainEval n).toLinearMap := by
  let ρ' : N →ₗ[ℂ] Module.End ℂ (D ⊗[ℂ] V) := (LinearMap.lTensorHom D).comp ρ
  apply TensorProduct.ext'
  intro d f
  let k := TensorProduct.mk ℂ D V d
  have hk (m : ℕ) (g : Cochain N V m) :
      tensorCochainEval m (d ⊗ₜ[ℂ] g) = k.compAlternatingMap g := by
    apply AlternatingMap.ext
    intro v
    exact tensorCochainEval_tmul m d g v
  have he := differential_natural ρ' b ρ b hb hb LinearMap.id k
    (fun x y ↦ rfl) (fun x v ↦ (LinearMap.lTensor_tmul D (ρ x) d v).symm) f
  simpa only [ρ', LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hk,
    AlternatingMap.compLinearMap_id] using he

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

/-- The identification of tensor coefficients with cochains is rational
for the normalizing group. -/
theorem tensorCochainEval_colinear (hB : AlgebraicPointsSeparate B)
    (cN : TauCeti.Comodule ℂ B N) (cD : TauCeti.Comodule ℂ B D) (cV : TauCeti.Comodule ℂ B V)
    (n : ℕ) :
    let _ := cD
    let _ := cochainComodule cN cV hB n
    let _ := cV
    ((tensorCochainEval (N := N) (D := D) (V := V) n).toLinearMap.rTensor B).comp
      (tensor ℂ B D (Cochain N V n)).coact =
      (cochainComodule cN (tensor ℂ B D V) hB n).coact.comp (tensorCochainEval n).toLinearMap := by
  let _ := cD
  let _ := cochainComodule cN cV hB n
  let _ := cV
  apply colinear_of_algebraicPoints hB
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d f =>
    apply AlternatingMap.ext
    intro v
    have h := congrArg (fun g : Cochain N (D ⊗[ℂ] V) n ↦ g v)
      (cochainComodule_atPoint cN (tensor ℂ B D V) hB (toConv p) n
        (tensorCochainEval n (d ⊗ₜ[ℂ] f)))
    simp only [LinearEquiv.coe_coe]
    rw [atPoint_tensor, tensorCochainEval_tmul]
    refine Eq.trans ?_ h.symm
    simp only [AlgHom.toLinearMap_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply, tensorCochainEval_tmul, atPoint_tensor]
    rw [cochainComodule_atPoint cN cV hB (toConv p)]
    rfl

end ClassicalFPP.LieCochain
