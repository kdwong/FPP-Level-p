import ClassicalFPP.InducedEnvelopingNormalizerAction

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {g l : Type u} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g) (β : l →ₗ⁅ℂ⁆ Module.End ℂ N)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "K" => inducedEnvelopingChains N
local notation "d" => inducedEnvelopingBoundary N
local notation "J" => inducedEnvelopingComplex N
local notation "E₀" => inducedEnvelopingDegreeZero N
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ j
local notation "L" => inducedEnvelopingNormalizerAction N j β

/-- The action of the enveloping algebra of the normalizing Lie algebra
on the induced exterior chains. -/
def inducedEnvelopingNormalizerLift (n : ℕ) :
    U l →ₐ[ℂ] Module.End (U g) (K n) :=
  UniversalEnvelopingAlgebra.lift ℂ (L n)

local notation "A" => inducedEnvelopingNormalizerLift N j β

variable (hβ : ∀ (x : l) (y : N), (β x y : g) = ⁅j x, (y : g)⁆)

include hβ in
theorem inducedEnvelopingNormalizerLift_boundary (a : U l) (n : ℕ) (w : K (n + 1)) :
    d n (A (n + 1) a w) = A n a (d n w) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing w with
  | «ι» x =>
    change d n (UniversalEnvelopingAlgebra.lift ℂ (L (n + 1)) (ι x) w) =
      UniversalEnvelopingAlgebra.lift ℂ (L n) (ι x) (d n w)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact (LinearMap.congr_fun (inducedEnvelopingNormalizerAction_boundary N j β hβ n x) w).symm
  | algebraMap c =>
    rw [(A (n + 1)).commutes, (A n).commutes]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact (d n).restrictScalars ℂ |>.map_smul c w
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- Each element of the normalizing enveloping algebra acts by a morphism
of the induced chain complex. -/
def inducedNormalizerChainEnd (a : U l) : J ⟶ J :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (A n a)) (fun n ↦ by
    have hd : (J).d (n + 1) n = ModuleCat.ofHom (d n) :=
      ChainComplex.of_d (fun n ↦ ModuleCat.of (U g) (K n))
        (fun n ↦ ModuleCat.ofHom (d n)) n
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact inducedEnvelopingNormalizerLift_boundary N j β hβ a n w)

private theorem inducedEnvelopingDegreeZero_unit (a : U g) :
    E₀ (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 0 Fin.elim0) = a := by
  simp only [inducedEnvelopingDegreeZero, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    exteriorPower.zeroEquiv_ιMulti, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

private theorem normalizerAction_degreeZero (x : l) (v : K 0) :
    E₀ (L 0 x v) = -(E₀ v * ι (j x)) := by
  let w := exteriorPower.ιMulti ℂ 0 (Fin.elim0 : Fin 0 → N)
  let swap := inducedEnvelopingChainsSwap N 0
  have hv : (E₀ v) ⊗ₜ[ℂ] w = v := (E₀).injective (inducedEnvelopingDegreeZero_unit N _)
  have hw : exteriorAction (β x) 0 w = 0 := by
    simp only [w, exteriorAction_apply, Finset.univ_eq_empty, Finset.sum_empty]
  have hL : L 0 x ((E₀ v) ⊗ₜ[ℂ] w) = (-(E₀ v * ι (j x))) ⊗ₜ[ℂ] w := by
    apply swap.injective
    rw [inducedEnvelopingChainsSwap_normalizerAction]
    change normalizingChainAction (envelopingChainAction (j x)) (β x) 0 (w ⊗ₜ[ℂ] E₀ v) =
      w ⊗ₜ[ℂ] (-(E₀ v * ι (j x)))
    simp only [normalizingChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, hw, TensorProduct.zero_tmul, zero_add, envelopingChainAction_apply]
  calc
    _ = E₀ (L 0 x ((E₀ v) ⊗ₜ[ℂ] w)) := by rw [hv]
    _ = _ := (congrArg E₀ hL).trans (inducedEnvelopingDegreeZero_unit N _)

/-- In degree zero the normalizing enveloping action is right multiplication
by the image under the enveloping anti-involution. -/
theorem inducedEnvelopingNormalizerLift_degreeZero (a : U l) (v : K 0) :
    E₀ (A 0 a v) = E₀ v * inc (envelopingAntipode a) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x =>
    change E₀ (UniversalEnvelopingAlgebra.lift ℂ (L 0) (ι x) v) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, normalizerAction_degreeZero,
      envelopingAntipode_ι, map_neg, TauCeti.UniversalEnvelopingAlgebra.map_ι, mul_neg]
  | algebraMap c =>
    rw [(A 0).commutes, envelopingAntipode_algebraMap, (inc).commutes]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      mul_smul_comm, mul_one]
    exact (E₀).restrictScalars ℂ |>.map_smul c v
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb, envelopingAntipode_mul, mul_assoc]

end ClassicalFPP.LieCochain
