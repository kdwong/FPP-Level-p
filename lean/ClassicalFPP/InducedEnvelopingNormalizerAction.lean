import ClassicalFPP.InducedEnvelopingResolution
import ClassicalFPP.NormalizingChainAction
import ClassicalFPP.ExteriorLieAction

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {g l : Type u} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g) (β : l →ₗ⁅ℂ⁆ Module.End ℂ N)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "K" => inducedEnvelopingChains N
local notation "swap" => inducedEnvelopingChainsSwap N

private def normalizerAtDegree (n : ℕ) (x : l) : Module.End (U g) (K n) :=
  TensorProduct.AlgebraTensorModule.map (-LinearMap.mulRight (U g) (ι (j x))) LinearMap.id +
    TensorProduct.AlgebraTensorModule.map LinearMap.id (exteriorAction (β x) n)

private theorem normalizerAtDegree_tmul (n : ℕ) (x : l) (a : U g) (w : ⋀[ℂ]^n N) :
    normalizerAtDegree N j β n x (a ⊗ₜ[ℂ] w) =
      (-(a * ι (j x))) ⊗ₜ[ℂ] w + a ⊗ₜ[ℂ] exteriorAction (β x) n w := by
  simp only [normalizerAtDegree, LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    LinearMap.neg_apply, LinearMap.mulRight_apply, LinearMap.id_apply]

/-- The normalizing Lie algebra acts on the induced exterior chains by its
exterior derivation together with negative right multiplication. -/
def inducedEnvelopingNormalizerAction (n : ℕ) : l →ₗ⁅ℂ⁆ Module.End (U g) (K n) where
  toFun := normalizerAtDegree N j β n
  map_add' x y := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a w
    have hb : exteriorAction (β (x + y)) n =
        exteriorAction (β x) n + exteriorAction (β y) n :=
      (exteriorActionLieHom (W := N) n).comp β |>.map_add x y
    have hj : ι (j (x + y)) = ι (j x) + ι (j y) := map_add ((ι : g →ₗ⁅ℂ⁆ U g).comp j) x y
    simp only [normalizerAtDegree_tmul, LinearMap.add_apply, hj, mul_add, neg_add_rev,
      TensorProduct.add_tmul, TensorProduct.tmul_add, hb]
    abel
  map_smul' c x := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a w
    have hb : exteriorAction (β (c • x)) n = c • exteriorAction (β x) n :=
      (exteriorActionLieHom (W := N) n).comp β |>.map_smul c x
    have hj : ι (j (c • x)) = c • ι (j x) := ((ι : g →ₗ⁅ℂ⁆ U g).comp j).map_smul c x
    simp only [normalizerAtDegree_tmul, hj, mul_smul_comm, ← smul_neg, TensorProduct.smul_tmul',
      hb, LinearMap.smul_apply, TensorProduct.tmul_smul, smul_add, RingHom.id_apply]
  map_lie' {x y} := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a w
    have hb : exteriorAction (β ⁅x, y⁆) n w =
        exteriorAction (β x) n (exteriorAction (β y) n w) -
          exteriorAction (β y) n (exteriorAction (β x) n w) := by
      have hb' := ((exteriorActionLieHom (W := N) n).comp β).map_lie x y
      change exteriorAction (β ⁅x, y⁆) n =
        ⁅exteriorAction (β x) n, exteriorAction (β y) n⁆ at hb'
      rw [hb']
      rfl
    have hj : ι (j ⁅x, y⁆) = ι (j x) * ι (j y) - ι (j y) * ι (j x) := by
      rw [j.map_lie, (ι : g →ₗ⁅ℂ⁆ U g).map_lie, Ring.lie_def]
    change normalizerAtDegree N j β n ⁅x, y⁆ (a ⊗ₜ[ℂ] w) =
      normalizerAtDegree N j β n x (normalizerAtDegree N j β n y (a ⊗ₜ[ℂ] w)) -
        normalizerAtDegree N j β n y (normalizerAtDegree N j β n x (a ⊗ₜ[ℂ] w))
    simp only [normalizerAtDegree_tmul, map_add, map_neg, hb, hj, mul_sub,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.neg_tmul, mul_assoc]
    abel

local notation "L" => inducedEnvelopingNormalizerAction N j β
local notation "ρ" => subalgebraEnvelopingChainAction N
private abbrev subalgebraBracket : N →ₗ[ℂ] N →ₗ[ℂ] N := (LieAlgebra.ad ℂ N).toLinearMap
local notation "b" => subalgebraBracket N

/-- The normalizing action on induced chains is the ordinary diagonal
normalizing action after interchanging factors. -/
theorem inducedEnvelopingChainsSwap_normalizerAction (n : ℕ) (x : l) (v : K n) :
    swap n (L n x v) =
      normalizingChainAction (envelopingChainAction (j x)) (β x) n (swap n v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | tmul a w =>
    change swap n (normalizerAtDegree N j β n x (a ⊗ₜ[ℂ] w)) =
      normalizingChainAction (envelopingChainAction (j x)) (β x) n (w ⊗ₜ[ℂ] a)
    rw [normalizerAtDegree_tmul, map_add]
    simp only [normalizingChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, envelopingChainAction_apply, inducedEnvelopingChainsSwap,
      TensorProduct.comm_tmul]
    exact add_comm _ _

variable (hβ : ∀ (x : l) (y : N), (β x y : g) = ⁅j x, (y : g)⁆)

include hβ in
/-- The normalizing Lie algebra acts by endomorphisms of the induced
Chevalley–Eilenberg complex. -/
theorem inducedEnvelopingNormalizerAction_boundary (n : ℕ) (x : l) :
    (L n x).comp (inducedEnvelopingBoundary N n) =
      (inducedEnvelopingBoundary N n).comp (L (n + 1) x) := by
  have hρ (y : N) (u : U g) :
      envelopingChainAction (j x) (ρ y u) =
          ρ (β x y) u + ρ y (envelopingChainAction (j x) u) := by
    change envelopingChainAction (j x) (envelopingChainAction (y : g) u) =
      envelopingChainAction (β x y : g) u + envelopingChainAction (y : g) (envelopingChainAction (j x) u)
    rw [hβ]
    exact envelopingChainAction_compatible (j x) (y : g) u
  have hb (y z : N) : β x (b y z) = b (β x y) z + b y (β x z) := by
    apply Subtype.ext
    change (β x ⁅y, z⁆ : g) = ⁅(β x y : g), (z : g)⁆ + ⁅(y : g), (β x z : g)⁆
    simp only [hβ, LieSubalgebra.coe_bracket]
    exact leibniz_lie (j x) (y : g) (z : g)
  have hc := normalizingChainAction_boundary ρ b (fun y z ↦ (lie_skew z y).symm)
    (envelopingChainAction (j x)) (β x) hρ hb n
  apply LinearMap.ext
  intro v
  apply (swap n).injective
  simp only [LinearMap.comp_apply, inducedEnvelopingChainsSwap_normalizerAction,
    inducedEnvelopingChainsSwap_boundary]
  exact LinearMap.congr_fun hc (swap (n + 1) v)

end ClassicalFPP.LieCochain
