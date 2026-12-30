import ClassicalFPP.OrdinaryFineDiagonalTensor
import ClassicalFPP.RationalPoints

/-! The residual character of the same occurring fine representation. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.OrdinaryInduction

private theorem tensor_zero_of_basis_components
    {U W J : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis J ℂ W)
    (z : U ⊗[ℂ] W) (hz : ∀ i, LinearMap.tensorComponent (b.coord i) z = 0) : z = 0 := by
  let a := Module.Free.chooseBasis ℂ U
  apply (a.tensorProduct b).repr.injective
  ext ⟨k, i⟩
  have hc : (a.tensorProduct b).coord (k, i) =
      (a.coord k).comp (LinearMap.tensorComponent (b.coord i)) := by
    apply TensorProduct.ext'
    intro u w
    simp only [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      LinearMap.comp_apply, LinearMap.tensorComponent_tmul, map_smul, smul_eq_mul, mul_comm]
  change (a.tensorProduct b).coord (k, i) z = (a.tensorProduct b).coord (k, i) 0
  rw [hc, LinearMap.comp_apply, hz i, map_zero]
  rw [map_zero]

variable {B g : Type} {U W J : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {P : GKCoordinates B g} [P.Presentation]

/-- A nonzero occurrence in a tensor product with a character basis
has a single injective character component. At every point acting
trivially on the first factor, that character acts on the entire
original fine representation. The character component is chosen once,
before quantifying over the points. -/
theorem fine_tensor_residual_character
    (gamma : Representations.{0} P) (weight : Module.Dual ℂ g)
    (hgamma : IsFineAt gamma weight)
    (dU : TauCeti.Comodule ℂ B U) (dW : TauCeti.Comodule ℂ B W)
    (b : Module.Basis J ℂ W) (chi : J → GroupLike ℂ B)
    (hb : ∀ i, dW.coact (b i) = b i ⊗ₜ[ℂ] (chi i : B))
    (f : gamma.V →ₗ[ℂ] (U ⊗[ℂ] W)) (hf : f ≠ 0)
    (hco : letI := dU; letI := dW;
      f.rTensor B ∘ₗ gamma.coact = (tensor ℂ B U W).coact ∘ₗ f) :
    ∃ i : J, ∀ p : B →ₐ[ℂ] ℂ,
      (∀ u, atPoint p dU u = u) →
      ∀ v : gamma.V, atPoint p gamma.coaction v = p (chi i : B) • v := by
  letI := gamma.coaction
  letI := dU
  letI := dW
  let dT := tensor ℂ B U W
  let fHom : letI := dT; Hom ℂ B gamma.V (U ⊗[ℂ] W) := ⟨f, hco⟩
  obtain ⟨i, hi⟩ : ∃ i : J,
      (LinearMap.tensorComponent (b.coord i)).comp f ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro v
    apply tensor_zero_of_basis_components b (f v)
    intro i
    exact LinearMap.congr_fun (h i) v
  let dI := RationalComodule.twist (V := U) (chi i)
  let kHom : letI := dT; letI := dI; Hom ℂ B (U ⊗[ℂ] W) U :=
    diagonalTensorCoordinate dU dW b chi hb i
  let q : letI := dI; Hom ℂ B gamma.V U := kHom.comp fHom
  have hq : letI := dI; q.toLinearMap ≠ 0 := hi
  have hinj := fine_compact_hom_injective gamma weight hgamma dI q hq
  refine ⟨i, fun p hp v ↦ hinj ?_⟩
  have he := atPoint_natural p q.toLinearMap q.map_coact v
  have ht (u : U) : atPoint p dI u = p (chi i : B) • atPoint p dU u := by
    change LinearMap.tensorComponent p.toLinearMap
      (RationalComodule.shift U (chi i : B) (dU.coact u)) =
        p (chi i : B) • LinearMap.tensorComponent p.toLinearMap (dU.coact u)
    generalize dU.coact u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, smul_add, hz, hw]
    | tmul u a =>
        simp [RationalComodule.shift, LinearMap.lTensor_tmul,
          LinearMap.tensorComponent_tmul, smul_smul, mul_comm]
  rw [← he, ht, hp, map_smul]

end ClassicalFPP.OrdinaryInduction
