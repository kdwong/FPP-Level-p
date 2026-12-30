import ClassicalFPP.RationalPointHomBialgebra
import ClassicalFPP.ProductPointEquivalence

/-! Regular inverse maps on the groups of complex points. -/

noncomputable section
open WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule
local notation "Pt[" C "]" => WithConv (C →ₐ[ℂ] ℂ)

section
variable {C D : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]

/-- Inverse regular maps, one multiplicative, give an isomorphism
of the two coordinate Hopf algebras when complex points separate functions. -/
theorem equiv_of_regular_inverse (hC : AlgebraicPointsSeparate C) (hD : AlgebraicPointsSeparate D)
    (f : C →ₐ[ℂ] D) (g : D →ₐ[ℂ] C)
    (a : Pt[D] → Pt[C]) (b : Pt[C] → Pt[D])
    (ha : ∀ k, (a k).ofConv = k.ofConv.comp f)
    (hb : ∀ k, (b k).ofConv = k.ofConv.comp g)
    (h₁ : Function.LeftInverse b a) (h₂ : Function.RightInverse b a)
    (hm : ∀ x y, a (x*y) = a x * a y) :
    ∃ φ : C ≃ₐc[ℂ] D, ∀ k, pointPullback φ.toBialgHom k = a k := by
  have ho : a 1 = 1 := by
    apply mul_left_cancel (a := a 1)
    rw [← hm,one_mul,mul_one]
  let ρ : Pt[D] →* Pt[C] := { toFun := a, map_one' := ho, map_mul' := hm }
  let u := bialgHomOfPointHom hD f ρ ha
  have hl : Function.LeftInverse g u := by
    intro x
    apply hC
    intro p
    have e := congrArg (fun k : Pt[C] ↦ k.ofConv x) (h₂ (toConv p))
    dsimp only at e
    rw [ha,AlgHom.comp_apply,hb] at e
    exact e
  have hr : Function.RightInverse g u := by
    intro x
    apply hD
    intro p
    have e := congrArg (fun k : Pt[D] ↦ k.ofConv x) (h₁ (toConv p))
    dsimp only at e
    rw [hb,AlgHom.comp_apply,ha] at e
    exact e
  exact ⟨BialgEquiv.ofBijective u ⟨hl.injective,hr.surjective⟩,
    fun k ↦ WithConv.ext (ha k).symm⟩

end

/-- Two regular maps to the compact factors determine a regular map to the product. -/
theorem product_regular_map (A D : Type) [CommRing A] [HopfAlgebra ℝ A]
    [CommRing D] [HopfAlgebra ℝ D] {S : Type} [CommRing S] [Algebra ℂ S]
    (f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] S) (g : (ℂ ⊗[ℝ] D) →ₐ[ℂ] S) :
    ∃ h : (ℂ ⊗[ℝ] (A ⊗[ℝ] D)) →ₐ[ℂ] S, ∀ k : Pt[S],
      productPointEquiv A D (toConv (k.ofConv.comp h)) =
        (toConv (k.ofConv.comp f),toConv (k.ofConv.comp g)) := by
  let E := productCoordinateTensorEquiv A D
  let L := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all ..)
  refine ⟨L.comp E.symm.toAlgHom,fun k ↦ Prod.ext ?_ ?_⟩
  · apply WithConv.ext
    apply AlgHom.ext
    intro x
    change k.ofConv (L (E.symm (productCoordinateInl A D x))) = k.ofConv (f x)
    rw [← productCoordinateTensorEquiv_inl A D x,AlgEquiv.symm_apply_apply]
    simp [L]
  · apply WithConv.ext
    apply AlgHom.ext
    intro x
    change k.ofConv (L (E.symm (productCoordinateInr A D x))) = k.ofConv (g x)
    rw [← productCoordinateTensorEquiv_inr A D x,AlgEquiv.symm_apply_apply]
    simp [L]

end ClassicalFPP.RationalComodule
