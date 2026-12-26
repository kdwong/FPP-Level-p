import ClassicalFPP.GradedTensorCoinvariants

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {B U V W ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  (t : AlgebraicGroupLieAlgebra ℂ B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "A[" V "]" => comoduleAction V (toConv (tangentFunctional B t))

local instance gradedKernelSourceTensorCoaction : TauCeti.Comodule ℂ B (U ⊗[ℂ] W) := tensor ℂ B U W
local instance gradedKernelTargetTensorCoaction : TauCeti.Comodule ℂ B (V ⊗[ℂ] W) := tensor ℂ B V W

include hD h₀ in
/-- A coefficient morphism induces an injection on tensor coinvariants if
every grading in its kernel is too large to pair with the second factor. -/
theorem coinvariantMap_tensorMap_injective_of_kernel_weight_bound
    (f : Hom ℂ B U V) (c : ℝ)
    (hK : letI : TauCeti.Comodule ℂ B (LinearMap.ker f.toLinearMap) := (RationalComodule.kernel f).instComodule
      (⨆ a : ℂ, (A[LinearMap.ker f.toLinearMap]).eigenspace a) = ⊤)
    (hKW : letI : TauCeti.Comodule ℂ B (LinearMap.ker f.toLinearMap) := (RationalComodule.kernel f).instComodule
      ∀ a : ℂ, a.re ≤ c → (A[LinearMap.ker f.toLinearMap]).eigenspace a = ⊥)
    (hW : (⨆ b : ℂ, (A[W]).eigenspace b) = ⊤)
    (hbound : ∀ b : ℂ, b.re < -c → (A[W]).eigenspace b = ⊥) :
    Function.Injective (coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))) := by
  let K := LinearMap.ker f.toLinearMap
  letI : TauCeti.Comodule ℂ B K := (RationalComodule.kernel f).instComodule
  let _ := tensor ℂ B K W
  let i := rationalKernelInclusion f
  let j := Hom.tensorMap i (Hom.id ℂ B W)
  let g := Hom.tensorMap f (Hom.id ℂ B W)
  have he : Function.Exact i.toLinearMap f.toLinearMap := by
    change Function.Exact K.subtype f.toLinearMap
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hx : Function.Exact j.toLinearMap g.toLinearMap := Module.Flat.rTensor_exact W he
  have hcoin := coinvariantMap_exact D hD i₀ h₀ j g hx
  let F := Hom.tensorMap (0 : Hom ℂ B K K) (Hom.id ℂ B W)
  have hsurj : Function.Surjective (coinvariantMap F) :=
    coinvariantMap_tensorMap_surjective_of_weight_bound t (0 : Hom ℂ B K K) c
      hK hW hbound (fun a ha ↦ (hKW a ha).le.trans bot_le)
  have hzero : F.toLinearMap = 0 := by
    apply TensorProduct.ext'
    intro k w
    change (0 : K) ⊗ₜ[ℂ] w = 0
    simp only [TensorProduct.zero_tmul]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx₀
  obtain ⟨y, rfl⟩ := (hcoin x).mp hx₀
  obtain ⟨z, hz⟩ := hsurj y
  obtain ⟨u, rfl⟩ := (coinvariantRelations B (K ⊗[ℂ] W)).mkQ_surjective z
  rw [coinvariantMap_mkQ, hzero, LinearMap.zero_apply, map_zero] at hz
  rw [← hz, map_zero]

end ClassicalFPP.CompactHecke

