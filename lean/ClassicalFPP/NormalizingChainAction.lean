import ClassicalFPP.RelativeLieChain

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]

local instance normalizingChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) :=
  TensorProduct.addCommGroup

/-- The diagonal action of endomorphisms on the exterior and coefficient
factors of the chains. -/
def normalizingChainAction (A : Module.End ℂ U) (D : Module.End ℂ W) (n : ℕ) :
    Module.End ℂ (Chains W U n) :=
  (exteriorAction D n).rTensor U + A.lTensor (⋀[ℂ]^n W)

private def precomposeNeg (A : Module.End ℂ U) : Module.End ℂ (U →ₗ[ℂ] E) :=
  -((LinearMap.llcomp ℂ U U E).flip A)

private theorem precomposeNeg_apply (A : Module.End ℂ U) (f : U →ₗ[ℂ] E) (u : U) :
    precomposeNeg A f u = -f (A u) := rfl

private theorem cochainOfMap_normalizingChainAction
    (A : Module.End ℂ U) (D : Module.End ℂ W) (n : ℕ) (F : Chains W U n →ₗ[ℂ] E) :
    cochainOfMap (F.comp (normalizingChainAction A D n)) =
      -cochainAction (precomposeNeg A) D n (cochainOfMap F) := by
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  change F (normalizingChainAction A D n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)) =
    -((precomposeNeg A (cochainOfMap F v)) u - (argumentAction D n (cochainOfMap F) v) u)
  simp only [normalizingChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, exteriorAction_apply, TensorProduct.sum_tmul, map_add, map_sum,
    precomposeNeg_apply, argumentAction_apply, LinearMap.sum_apply, cochainOfMap_apply]
  abel

/-- A derivation of the Lie algebra and a compatible derivation of its
coefficient action act diagonally on the chains and commute with the boundary. -/
theorem normalizingChainAction_boundary (ρ : W →ₗ[ℂ] Module.End ℂ U)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (hsk : ∀ x y, b y x = -b x y)
    (A : Module.End ℂ U) (D : Module.End ℂ W)
    (hA : ∀ y u, A (ρ y u) = ρ (D y) u + ρ y (A u))
    (hD : ∀ y z, D (b y z) = b (D y) z + b y (D z)) (n : ℕ) :
    (normalizingChainAction A D n).comp (boundary ρ b n) =
      (boundary ρ b n).comp (normalizingChainAction A D (n + 1)) := by
  let C := Chains W U n
  let F := LinearMap.id (R := ℂ) (M := C)
  have hp (y : W) (f : U →ₗ[ℂ] C) :
      precomposeNeg (E := C) A (dualCoefficientAction ρ y f) =
        dualCoefficientAction ρ (D y) f + dualCoefficientAction ρ y (precomposeNeg (E := C) A f) := by
    apply LinearMap.ext
    intro u
    simp only [precomposeNeg_apply, dualCoefficientAction_apply, LinearMap.add_apply,
      hA, map_add]
    abel
  apply (chainHomEquiv (W := W) (U := U) (E := C) (n := n + 1)).injective
  change cochainOfMap _ = cochainOfMap _
  rw [cochainOfMap_normalizingChainAction, cochainOfMap_boundary ρ b hsk]
  have h := action_differential (dualCoefficientAction ρ) b (precomposeNeg A) D hp hD
    (cochainOfMap F)
  rw [← cochainOfMap_boundary ρ b hsk, LinearMap.id_comp] at h
  have he := cochainOfMap_normalizingChainAction A D n F
  rw [LinearMap.id_comp] at he
  rw [h, he]
  exact map_neg (differential (dualCoefficientAction ρ) b n) _

end ClassicalFPP.LieCochain
