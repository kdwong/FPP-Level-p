import ClassicalFPP.InducedEnvelopingResolution

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {g V : Type u} [LieRing g] [LieAlgebra ℂ g] (N : LieSubalgebra ℂ g)
  [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "K" => inducedEnvelopingChains N

private def evalAtUnit (n : ℕ) (F : K n →ₗ[U] V) :
    Cochain N V n :=
  ((TensorProduct.AlgebraTensorModule.curry F) 1).compAlternatingMap (exteriorPower.ιMulti ℂ n)

/-- Evaluation at the enveloping unit identifies homomorphisms out of
the induced exterior chains with ordinary alternating cochains. -/
def inducedEnvelopingCochainEval (n : ℕ) :
    (K n →ₗ[U] V) ≃ₗ[ℂ] Cochain N V n := by
  let φ : (K n →ₗ[U] V) →ₗ[ℂ] Cochain N V n :=
    { toFun := evalAtUnit N n
      map_add' := fun F G ↦ by ext v; rfl
      map_smul' := fun c F ↦ by ext v; rfl }
  apply LinearEquiv.ofBijective φ
  constructor
  · intro F G h
    apply TensorProduct.AlgebraTensorModule.ext
    intro a w
    have he : TensorProduct.AlgebraTensorModule.curry F 1 =
        TensorProduct.AlgebraTensorModule.curry G 1 := by
      apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n N)
      rintro _ ⟨v, rfl⟩
      exact DFunLike.congr_fun h v
    have ha : a ⊗ₜ[ℂ] w = a • ((1 : U) ⊗ₜ[ℂ] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul]
    exact congrArg (a • ·) (LinearMap.congr_fun he w)
  · intro f
    let F := exteriorPower.alternatingMapLinearEquiv f
    let f' : U →ₗ[U] (⋀[ℂ]^n N) →ₗ[ℂ] V :=
      { toFun := fun a ↦ a • F
        map_add' := fun a b ↦ add_smul a b F
        map_smul' := fun a b ↦ mul_smul a b F }
    refine ⟨TensorProduct.AlgebraTensorModule.lift f', ?_⟩
    apply AlternatingMap.ext
    intro v
    change TensorProduct.AlgebraTensorModule.lift f' (1 ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v) = f v
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change (1 : U) • F (exteriorPower.ιMulti ℂ n v) = f v
    rw [one_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

@[simp]
theorem inducedEnvelopingCochainEval_apply (n : ℕ) (F : K n →ₗ[U] V) (v : Fin n → N) :
    inducedEnvelopingCochainEval N n F v = F (1 ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v) := rfl

private abbrev subalgebraBracket : N →ₗ[ℂ] N →ₗ[ℂ] N := (LieAlgebra.ad ℂ N).toLinearMap
local notation "b" => subalgebraBracket N
local notation "ρ" => subalgebraEnvelopingChainAction N
local notation "E" => inducedEnvelopingCochainEval N

/-- The restricted coefficient action of the subalgebra on an ambient
enveloping module. -/
abbrev inducedEnvelopingCoefficientAction : N →ₗ[ℂ] Module.End ℂ V :=
  (Algebra.lsmul ℂ ℂ V).toLinearMap.comp ((ι : g →ₗ⁅ℂ⁆ U).comp N.incl).toLinearMap

local notation "ρV" => inducedEnvelopingCoefficientAction (V := V) N

/-- Evaluation at the unit takes precomposition with the enveloping
boundary to the usual Chevalley–Eilenberg differential. -/
theorem inducedEnvelopingCochainEval_comp_boundary (n : ℕ) (F : K n →ₗ[U] V) :
    E (n + 1) (F.comp (inducedEnvelopingBoundary N n)) =
      differential ρV b n (E n F) := by
  let swap := inducedEnvelopingChainsSwap N
  let G := (F.restrictScalars ℂ).comp (swap n).symm.toLinearMap
  let ev := LinearMap.applyₗ (R := ℂ) (M₂ := V) (1 : U)
  have hG : ev.compAlternatingMap (cochainOfMap G) = E n F := rfl
  have hρ (x : N) (v : Fin n → N) :
      ev (dualCoefficientAction ρ x (cochainOfMap G v)) =
        ρV x (ev (cochainOfMap G v)) := by
    change -F ((-(1 * ι (x : g))) ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v) =
      ι (x : g) • F ((1 : U) ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v)
    rw [one_mul, TensorProduct.neg_tmul, map_neg, neg_neg,
      show (ι (x : g)) ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v =
        (ι (x : g)) • ((1 : U) ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
  have hn := differential_natural_on ρV b (dualCoefficientAction ρ) b
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    LinearMap.id ev (fun _ _ ↦ rfl) (cochainOfMap G) hρ
  rw [AlternatingMap.compLinearMap_id, AlternatingMap.compLinearMap_id, hG,
    ← cochainOfMap_boundary ρ b (fun x y ↦ (lie_skew y x).symm)] at hn
  apply AlternatingMap.ext
  intro v
  have hv := DFunLike.congr_fun hn v
  change F ((swap n).symm (boundary ρ b n (swap (n + 1) ((1 : U) ⊗ₜ[ℂ]
      exteriorPower.ιMulti ℂ (n + 1) v)))) = _ at hv
  rw [← inducedEnvelopingChainsSwap_boundary, LinearEquiv.symm_apply_apply] at hv
  exact hv

end ClassicalFPP.LieCochain
