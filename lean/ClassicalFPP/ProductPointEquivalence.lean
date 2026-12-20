import ClassicalFPP.ProductCoordinateTensor
import ClassicalFPP.ComplexPointHom

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP

private def pointPullback {C D : Type*} [CommRing C] [Bialgebra ℂ C]
    [CommRing D] [Bialgebra ℂ D] (f : C →ₐc[ℂ] D) :
    WithConv (D →ₐ[ℂ] ℂ) →* WithConv (C →ₐ[ℂ] ℂ) where
  toFun p := toConv (p.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext a
    change (1 : WithConv (D →ₐ[ℂ] ℂ)) (f a) = (1 : WithConv (C →ₐ[ℂ] ℂ)) a
    rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply f]
  map_mul' p q := by
    apply WithConv.ofConv_injective
    exact AlgHom.convMul_comp_bialgHom_distrib p q f

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

/-- The existing convolution group structure, with the product coefficient algebra explicit. -/
instance productPointGroup : Group (WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ)) :=
  AlgHom.convGroup (R := ℂ) (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (C := ℂ)

private def productPointRestriction :
    WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) →*
      (WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ) × WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) :=
  (pointPullback (C := ℂ ⊗[ℝ] A₁) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (productCoordinateInl A₁ A₂)).prod
    (pointPullback (C := ℂ ⊗[ℝ] A₂) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (productCoordinateInr A₁ A₂))

private theorem productPointRestriction_bijective :
    Function.Bijective (productPointRestriction A₁ A₂) := by
  let Γ := productCoordinateTensorEquiv A₁ A₂
  constructor
  · intro p q hpq
    have hl := congrArg (fun r => r.1.ofConv) hpq
    have hr := congrArg (fun r => r.2.ofConv) hpq
    have he : p.ofConv.comp Γ.toAlgHom = q.ofConv.comp Γ.toAlgHom := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro x
        change p.ofConv (Γ (x ⊗ₜ[ℂ] 1)) = q.ofConv (Γ (x ⊗ₜ[ℂ] 1))
        rw [productCoordinateTensorEquiv_inl]
        exact AlgHom.congr_fun hl x
      · apply AlgHom.ext
        intro y
        change p.ofConv (Γ (1 ⊗ₜ[ℂ] y)) = q.ofConv (Γ (1 ⊗ₜ[ℂ] y))
        rw [productCoordinateTensorEquiv_inr]
        exact AlgHom.congr_fun hr y
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    obtain ⟨t, rfl⟩ := Γ.surjective a
    exact AlgHom.congr_fun he t
  · rintro ⟨p, q⟩
    let L := Algebra.TensorProduct.lift p.ofConv q.ofConv (fun _ _ => Commute.all ..)
    let χ : WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) := toConv (L.comp Γ.symm.toAlgHom)
    refine ⟨χ, ?_⟩
    apply Prod.ext
    · apply WithConv.ext
      apply AlgHom.ext
      intro x
      change L (Γ.symm (productCoordinateInl A₁ A₂ x)) = p.ofConv x
      rw [← productCoordinateTensorEquiv_inl A₁ A₂ x, AlgEquiv.symm_apply_apply]
      simp [L]
    · apply WithConv.ext
      apply AlgHom.ext
      intro y
      change L (Γ.symm (productCoordinateInr A₁ A₂ y)) = q.ofConv y
      rw [← productCoordinateTensorEquiv_inr A₁ A₂ y, AlgEquiv.symm_apply_apply]
      simp [L]

/-- The points of the product compact coordinate algebra form the product point group. -/
def productPointEquiv :
    WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) ≃*
      (WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ) × WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) :=
  MulEquiv.ofBijective (productPointRestriction A₁ A₂) (productPointRestriction_bijective A₁ A₂)

theorem productPointEquiv_fst (p : WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ)) :
    (productPointEquiv A₁ A₂ p).1.ofConv = p.ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom := rfl

theorem productPointEquiv_snd (p : WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ)) :
    (productPointEquiv A₁ A₂ p).2.ofConv = p.ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom := rfl

end ClassicalFPP
