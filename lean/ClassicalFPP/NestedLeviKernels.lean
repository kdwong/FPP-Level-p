import ClassicalFPP.LeviRestrictionDescent

/-! Transitivity of evaluation kernels in a chain of compact Levis. -/

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X : Representations.{0} P} {Y : Representations.{0} Q}

variable {C l' E : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing l'] [LieAlgebra ℂ l'] {Q' : GKCoordinates C l'} [Q'.Presentation]
    {Z : Representations.{0} Q'} [AddCommGroup E] [Module ℂ E]

/-- For nested compact groups, vanishing of the restriction to
the larger group implies vanishing of the restriction to the
smaller one. In both realizations evaluation at the identity is
the same map. -/
theorem nested_restriction_zero
    (r : A →ₐ[ℂ] B) (r' : A →ₐ[ℂ] C) (f : B →ₐ[ℂ] C) (hf : f.comp r = r')
    (R : X.V →ₗ[ℂ] Y.V) (S : X.V →ₗ[ℂ] Z.V)
    (hR : ∀ (k : B →ₐ[ℂ] ℂ) v, atPoint k Y.coaction (R v) =
      R (atPoint (k.comp r) X.coaction v))
    (hS : ∀ (k : C →ₐ[ℂ] ℂ) v, atPoint k Z.coaction (S v) =
      S (atPoint (k.comp r') X.coaction v))
    (a : Y.V →ₗ[ℂ] E) (b : Z.V →ₗ[ℂ] E)
    (h : ∀ v, a (R v) = b (S v))
    (hb : ∀ z, (∀ k : WithConv (C →ₐ[ℂ] ℂ), b (atPoint k.ofConv Z.coaction z) = 0) → z = 0)
    (v : X.V) (hv : R v = 0) : S v = 0 := by
  apply hb
  intro k
  have he : k.ofConv.comp r' = (k.ofConv.comp f).comp r := by subst r'; rfl
  rw [hS, he, ← h, ← hR, hv, map_zero, map_zero]

/-- If an endomorphism is induced from the smaller Levi, it
preserves the kernel of restriction to the larger Levi. -/
theorem nested_restriction_invariant
    (r : A →ₐ[ℂ] B) (r' : A →ₐ[ℂ] C) (f : B →ₐ[ℂ] C) (hf : f.comp r = r')
    (R : X.V →ₗ[ℂ] Y.V) (S : X.V →ₗ[ℂ] Z.V)
    (hR : ∀ (k : B →ₐ[ℂ] ℂ) v, atPoint k Y.coaction (R v) =
      R (atPoint (k.comp r) X.coaction v))
    (hS : ∀ (k : C →ₐ[ℂ] ℂ) v, atPoint k Z.coaction (S v) =
      S (atPoint (k.comp r') X.coaction v))
    (a : Y.V →ₗ[ℂ] E) (b : Z.V →ₗ[ℂ] E) (h : ∀ v, a (R v) = b (S v))
    (ha : ∀ z, (∀ k : WithConv (B →ₐ[ℂ] ℂ), a (atPoint k.ofConv Y.coaction z) = 0) → z = 0)
    (hb : ∀ z, (∀ k : WithConv (C →ₐ[ℂ] ℂ), b (atPoint k.ofConv Z.coaction z) = 0) → z = 0)
    (p : X ⟶ X) (q : Z ⟶ Z) (hp : ∀ v, S (Representations.linearMap p v) = Representations.linearMap q (S v))
    (v : X.V) (hv : R v = 0) : R (Representations.linearMap p v) = 0 := by
  apply ha
  intro k
  have hz : R (atPoint (k.ofConv.comp r) X.coaction v) = 0 := by rw [← hR, hv, map_zero]
  have hz' := nested_restriction_zero (X := X) (Y := Y) (Z := Z)
    r r' f hf R S hR hS a b h hb _ hz
  rw [hR, morphism_at_point, h, hp, hz', map_zero, map_zero]

end ClassicalFPP.SectionFour
