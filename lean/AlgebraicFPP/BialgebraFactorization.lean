import ClassicalFPP.InjectiveCorestriction

/-! Factorization of a morphism of affine groups through a
quotient, expressed on coordinate algebras. -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP

variable {A B C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]

theorem bialgebra_factorization (f : A →ₐc[ℂ] C) (i : B →ₐc[ℂ] C)
    (hi : Function.Injective i) (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : A →ₐc[ℂ] B, i.comp g = f := by
  choose u hu using h
  let g : A →ₐ[ℂ] B :=
    { toFun := u
      map_zero' := hi (by rw [hu,map_zero,map_zero])
      map_one' := hi (by rw [hu,map_one,map_one])
      map_add' := fun x y ↦ hi (by rw [hu,map_add,map_add,hu,hu])
      map_mul' := fun x y ↦ hi (by rw [hu,map_mul,map_mul,hu,hu])
      commutes' := fun z ↦ hi (by rw [hu,AlgHomClass.commutes,AlgHomClass.commutes]) }
  have hg (x) : i (g x) = f x := hu x
  have he : (Bialgebra.counitAlgHom ℂ B).comp g = Bialgebra.counitAlgHom ℂ A := by
    apply AlgHom.ext
    intro x
    change Coalgebra.counit (R := ℂ) (g x) = Coalgebra.counit (R := ℂ) x
    rw [← CoalgHomClass.counit_comp_apply i, hg, CoalgHomClass.counit_comp_apply]
  have hd : (Algebra.TensorProduct.map g g).comp (Bialgebra.comulAlgHom ℂ A) =
      (Bialgebra.comulAlgHom ℂ B).comp g := by
    apply AlgHom.ext
    intro x
    change TensorProduct.map g.toLinearMap g.toLinearMap (Coalgebra.comul x) =
      Coalgebra.comul (g x)
    apply TensorProduct.map_injective_of_flat_flat i.toCoalgHom.toLinearMap
      i.toCoalgHom.toLinearMap hi hi
    have hmap (t : A ⊗[ℂ] A) :
        TensorProduct.map i.toLinearMap i.toLinearMap
            (TensorProduct.map g.toLinearMap g.toLinearMap t) =
          TensorProduct.map f.toLinearMap f.toLinearMap t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change i (g x) ⊗ₜ[ℂ] i (g y) = f x ⊗ₜ[ℂ] f y
        rw [hg,hg]
    exact (hmap _).trans ((CoalgHomClass.map_comp_comul_apply f x).trans
      ((congrArg (Coalgebra.comul (R := ℂ)) (hg x).symm).trans
        (CoalgHomClass.map_comp_comul_apply i (g x)).symm))
  refine ⟨BialgHom.ofAlgHom g he hd, ?_⟩
  apply BialgHom.coe_toAlgHom_injective
  exact AlgHom.ext hg

end ClassicalFPP
