import ClassicalFPP.InducedEnvelopingCochainEval
import ClassicalFPP.InducedEnvelopingNormalizerAction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {g l V : Type u} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g) (β : l →ₗ⁅ℂ⁆ Module.End ℂ N)
  [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "K" => inducedEnvelopingChains N
local notation "L" => inducedEnvelopingNormalizerAction N j β
local notation "E" => inducedEnvelopingCochainEval (V := V) N

/-- Under evaluation at the enveloping unit, negative precomposition by
the normalizing Lie algebra action is the ordinary Lie derivative on cochains. -/
theorem inducedEnvelopingCochainEval_comp_normalizer_neg (n : ℕ) (x : l)
    (F : K n →ₗ[U] V) :
    E n (-(F.comp (L n x))) =
      cochainAction (Algebra.lsmul ℂ ℂ V (ι (j x))) (β x) n (E n F) := by
  apply AlternatingMap.ext
  intro v
  let w := exteriorPower.ιMulti ℂ n v
  let swap := inducedEnvelopingChainsSwap N n
  have hL : L n x ((1 : U) ⊗ₜ[ℂ] w) =
      (-(ι (j x))) ⊗ₜ[ℂ] w + (1 : U) ⊗ₜ[ℂ] exteriorAction (β x) n w := by
    apply swap.injective
    rw [inducedEnvelopingChainsSwap_normalizerAction, map_add]
    change normalizingChainAction (envelopingChainAction (j x)) (β x) n (w ⊗ₜ[ℂ] (1 : U)) =
      w ⊗ₜ[ℂ] (-(ι (j x))) + exteriorAction (β x) n w ⊗ₜ[ℂ] (1 : U)
    simp only [normalizingChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, envelopingChainAction_apply, one_mul]
    exact add_comm _ _
  change -F (L n x ((1 : U) ⊗ₜ[ℂ] w)) =
    ι (j x) • F ((1 : U) ⊗ₜ[ℂ] w) - argumentAction (β x) n (E n F) v
  rw [hL, map_add, TensorProduct.neg_tmul, map_neg, neg_add_rev,
    neg_neg, sub_eq_neg_add, argumentAction_apply]
  rw [show (ι (j x)) ⊗ₜ[ℂ] w = (ι (j x)) • ((1 : U) ⊗ₜ[ℂ] w) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  simp only [w, map_smul, exteriorAction_apply, TensorProduct.tmul_sum, map_sum,
    inducedEnvelopingCochainEval_apply]

end ClassicalFPP.LieCochain
