import SharedGK.MultiplicitySpaces.HomMultiplicity
import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalComoduleProduct

/-! Multiplicity spaces under lifting, change of realization and twisting. -/

noncomputable section

open HopfAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.ABPTV

universe u

variable {U V W X : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- Lift the prescribed maps on each copy through a surjection of intertwining
spaces. The pairing and image conditions are independent of the lift. -/
theorem multiplicityTransfer_of_lift {M N : Type u} {Y R : Type*}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup R] [Module ℂ R]
    (E : M →ₗ[ℂ] U →ₗ[ℂ] W) (F : N →ₗ[ℂ] V →ₗ[ℂ] X)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ)
    (I : Submodule ℂ X) (i : U →ₗ[ℂ] V) (hi : Function.Injective i)
    (inc : Y →ₗ[ℂ] R) (out : Y →ₗ[ℂ] N) (a : M →ₗ[ℂ] R)
    (hsurj : Function.Surjective inc) (c : ℝ) (hc : 0 < c)
    (hI : ∀ f y, inc y = a f → ∀ v, F (out y) v ∈ I)
    (hpair : ∀ f g y z, inc y = a f → inc z = a g → ∀ v w,
      h (F (out y) (i v)) (F (out z) (i w)) = (c : ℂ) * b (E f v) (E g w)) :
    MultiplicityTransfer E F b h I := by
  obtain ⟨s, hs⟩ := inc.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let l := s.comp a
  have hl (f) : inc (l f) = a f := LinearMap.congr_fun hs (a f)
  exact ⟨i, out.comp l, c, hi, hc, fun f ↦ hI f _ (hl f),
    fun f g ↦ hpair f g _ _ (hl f) (hl g)⟩

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

/-- Untwisting both arguments preserves the evaluation of each intertwiner. -/
theorem simultaneous_twist_evaluation
    (χ : GroupLike ℂ B) (a : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (w : TauCeti.Comodule ℂ B W) (x : TauCeti.Comodule ℂ B X)
    (e : W ≃ₗ[ℂ] U) (l : X ≃ₗ[ℂ] V)
    (he : letI := a
          e.toLinearMap.rTensor B ∘ₗ w.coact = (twist (V := U) χ).coact ∘ₗ e.toLinearMap)
    (hl : letI := d
          l.toLinearMap.rTensor B ∘ₗ x.coact = (twist (V := V) χ).coact ∘ₗ l.toLinearMap) :
    ∃ m : linearIntertwiners a d ≃ₗ[ℂ] linearIntertwiners w x, ∀ f q,
      l (typeEvaluation w x (m f) q) = typeEvaluation a d f (e q) := by
  letI := a
  letI := d
  letI := w
  letI := x
  letI : TauCeti.Comodule ℂ B U := twist χ
  letI : TauCeti.Comodule ℂ B V := twist χ
  refine ⟨(SectionFour.characterTwistHomEquiv χ a d).trans
    (linearEquivComoduleHomCongr e l he hl).symm, fun f q ↦ ?_⟩
  exact l.apply_symm_apply (typeEvaluation a d f (e q))

/-- Transporting the compact type leaves the normalized form on its copies
unchanged under the natural identification of the two multiplicity spaces. -/
theorem multiplicityForm_of_transport
    (a : TauCeti.Comodule ℂ B U) (v : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B X)
    (e : V ≃ₗ[ℂ] U) (he : v = transport a e) (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ)
    (hm : ∃ m, IsMultiplicityForm (typeEvaluation v d) h m) :
    ∃ m, IsMultiplicityForm (typeEvaluation a d) h m := by
  subst v
  obtain ⟨m, p, hp, hf⟩ := hm
  letI := a
  letI := d
  letI := transport a e
  have hd : (LinearMap.id : Module.End ℂ X).rTensor B ∘ₗ d.coact = d.coact ∘ₗ LinearMap.id := by
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
  let j := (linearEquivComoduleHomCongr e (LinearEquiv.refl ℂ X)
    (transportHom a e).map_coact hd).symm.toLinearMap
  let i := e.symm.toLinearMap
  refine ⟨(m.comp j).compl₂ j, (p.comp i).compl₂ i, ?_, ?_⟩
  · intro u hu
    exact hp (e.symm u) (fun h ↦ hu (e.symm.injective (h.trans e.symm.map_zero.symm)))
  · intro f g u w
    have hv := hf (j f) (j g) (e.symm u) (e.symm w)
    change h (typeEvaluation a d f (e (e.symm u))) (typeEvaluation a d g (e (e.symm w))) =
      m (j f) (j g) * p (e.symm u) (e.symm w) at hv
    rw [e.apply_symm_apply, e.apply_symm_apply] at hv
    exact hv

end ClassicalFPP.ABPTV
