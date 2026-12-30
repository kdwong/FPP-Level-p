import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalTwist
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A fine representation occurring in a tensor product with a diagonal
factor has a nonzero injective character component. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.OrdinaryInduction

variable {B g : Type} {U W J : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {P : GKCoordinates B g} [P.Presentation]

/-- A fine representation is irreducible already for its rational
compact action, since its infinitesimal action is scalar. -/
theorem fine_compact_simple (gamma : Representations.{0} P) (weight : Module.Dual ℂ g)
    (hgamma : IsFineAt gamma weight) :
    letI := gamma.coaction
    ∀ S : TauCeti.Subcomodule ℂ B gamma.V, S = ⊥ ∨ S = ⊤ := by
  letI := gamma.coaction
  intro S
  exact hgamma.2.1.2 S (fun X v hv ↦ by
    rw [hgamma.2.2 X v]
    exact S.toSubmodule.smul_mem (weight X) hv)

/-- Every nonzero rational compact morphism from a fine representation
is injective. The target need not carry an infinitesimal action. -/
theorem fine_compact_hom_injective
    (gamma : Representations.{0} P) (weight : Module.Dual ℂ g)
    (hgamma : IsFineAt gamma weight) (d : TauCeti.Comodule ℂ B U)
    (f : letI := gamma.coaction; letI := d; Hom ℂ B gamma.V U)
    (hf : letI := gamma.coaction; letI := d; f.toLinearMap ≠ 0) :
    letI := gamma.coaction; letI := d; Function.Injective f.toLinearMap := by
  letI := gamma.coaction
  letI := d
  let K := RationalComodule.kernel f
  rcases fine_compact_simple gamma weight hgamma K with hK | hK
  · apply LinearMap.ker_eq_bot.mp
    change K.toSubmodule = ⊥
    rw [hK]
    rfl
  · exfalso
    apply hf
    apply LinearMap.ext
    intro v
    have hv : v ∈ K := hK ▸ TauCeti.Subcomodule.mem_top v
    exact hv

/-- Projection onto a character basis vector of the second tensor
factor is a rational morphism to the corresponding character twist
of the first factor. -/
def diagonalTensorCoordinate
    (dU : TauCeti.Comodule ℂ B U) (dW : TauCeti.Comodule ℂ B W)
    (b : Module.Basis J ℂ W) (chi : J → GroupLike ℂ B)
    (hb : ∀ j, dW.coact (b j) = b j ⊗ₜ[ℂ] (chi j : B)) (i : J) :
    letI := dU
    letI := dW
    letI := tensor ℂ B U W
    letI := RationalComodule.twist (V := U) (chi i)
    Hom ℂ B (U ⊗[ℂ] W) U := by
  letI := dU
  letI := dW
  let dT := tensor ℂ B U W
  let dTwist := RationalComodule.twist (V := U) (chi i)
  have ht (u : U) (w : W) : dT.coact (u ⊗ₜ[ℂ] w) =
      tensorCombine (dU.coact u ⊗ₜ[ℂ] dW.coact w) := rfl
  letI := dT
  letI := dTwist
  let k : U ⊗[ℂ] W →ₗ[ℂ] U := LinearMap.tensorComponent (b.coord i)
  refine ⟨k, ?_⟩
  apply TensorProduct.ext'
  intro u w
  have he : ((k.rTensor B).comp dT.coact).comp
      (TensorProduct.mk ℂ U W u) =
      (dTwist.coact.comp k).comp
        (TensorProduct.mk ℂ U W u) := by
    apply b.ext
    intro j
    change k.rTensor B (dT.coact (u ⊗ₜ[ℂ] b j)) =
      dTwist.coact (k (u ⊗ₜ[ℂ] b j))
    rw [ht, hb j]
    change k.rTensor B (tensorCombine (dU.coact u ⊗ₜ[ℂ] (b j ⊗ₜ[ℂ] (chi j : B)))) =
      RationalComodule.shift U (chi i : B) (dU.coact (b.coord i (b j) • u))
    rw [map_smul]
    generalize dU.coact u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
        simp only [TensorProduct.add_tmul, map_add, smul_add, hz, hz']
    | tmul v a =>
        by_cases hji : j = i
        · subst j
          simp [k, tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
            LinearMap.tensorComponent_tmul, Module.Basis.coord_apply,
            RationalComodule.shift, LinearMap.lTensor_tmul, mul_comm]
        · simp [k, tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
            LinearMap.tensorComponent_tmul, Module.Basis.coord_apply, hji,
            Ne.symm hji]
  exact LinearMap.congr_fun he w

end ClassicalFPP.OrdinaryInduction
