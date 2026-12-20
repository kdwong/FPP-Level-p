import ClassicalFPP.InjectiveCorestriction

/-! Invariant linear projections remain invariant after restriction of a rational
compact action. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

variable {B A V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An invariant projection remains invariant under every homomorphism of
the full compact coordinate Hopf algebras. -/
theorem invariantProjection_corestrict (φ : B →ₐc[ℂ] A)
    (d : TauCeti.Comodule ℂ B V) (π : V →ₗ[ℂ] W)
    (h : ∀ v, π.rTensor B (d.coact v) = π v ⊗ₜ[ℂ] (1 : B))
    (v : V) :
    π.rTensor A ((corestrictRationalComodule φ.toCoalgHom d).coact v) =
      π v ⊗ₜ[ℂ] (1 : A) := by
  let := d
  change π.rTensor A (φ.toCoalgHom.toLinearMap.lTensor V (d.coact v)) = _
  have hcomm (z : V ⊗[ℂ] B) :
      π.rTensor A (φ.toCoalgHom.toLinearMap.lTensor V z) =
        φ.toCoalgHom.toLinearMap.lTensor W (π.rTensor B z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x b => rfl
  calc
    _ = φ.toCoalgHom.toLinearMap.lTensor W (π.rTensor B (d.coact v)) :=
      hcomm (d.coact v)
    _ = π v ⊗ₜ[ℂ] (1 : A) := by
      rw [h]
      change π v ⊗ₜ[ℂ] φ (1 : B) = _
      rw [map_one]

end ClassicalFPP
