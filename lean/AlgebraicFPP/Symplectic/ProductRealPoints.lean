import AlgebraicFPP.Symplectic.RealQuotientPoint
import ClassicalFPP.CompactRealPoints
import ClassicalFPP.ProductCompactPoints

/-! The real points of a product in complex coordinate algebras. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme WithConv Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule
variable (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

local notation "K[" R "]" => points ℝ (Spec (CommRingCat.of R)) ℝ

/-- Every complex point fixed by conjugation on the product comes
from two real points of the factors. -/
theorem product_real_points_full
    (u : WithConv ((ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐ[ℂ] ℂ))
    (hu : (CoordinateConjugation.complexification (A ⊗[ℝ] B)).point u = u) :
    ∃ k, productPointHom A B (CompactRealPoints.pointHom A)
      (CompactRealPoints.pointHom B) k = u := by
  obtain ⟨p, hp⟩ := realPoint_of_fixed u hu
  let f := p.comp (Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] (A ⊗[ℝ] B))
  let g := p.comp (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] (A ⊗[ℝ] B))
  let a := Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)
  let b := Spec.mapMulEquiv (R := ℝ) (S := B) (T := ℝ)
  let r₁ (x : K[A]) := (a.symm x).ofConv
  let r₂ (x : K[B]) := (b.symm x).ofConv
  let k := a (toConv f)
  let l := b (toConv g)
  have hk : r₁ k = f := congrArg WithConv.ofConv (a.symm_apply_apply (toConv f))
  have hl : r₂ l = g := congrArg WithConv.ofConv (b.symm_apply_apply (toConv g))
  have he : Algebra.TensorProduct.lift (r₁ k) (r₂ l) (fun _ _ ↦ Commute.all ..) = p := by
    rw [hk, hl]
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all ..) (x ⊗ₜ[ℝ] 1) = p (x ⊗ₜ[ℝ] 1)
      simp [f]
    · apply AlgHom.ext
      intro y
      change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all ..) (1 ⊗ₜ[ℝ] y) = p (1 ⊗ₜ[ℝ] y)
      simp [g]
  refine ⟨(k, l), WithConv.ext ?_⟩
  rw [productPointHom_real A B _ _ r₁ r₂ (fun _ ↦ rfl) (fun _ ↦ rfl), he, hp]

end ClassicalFPP.CompactMultiplicity
