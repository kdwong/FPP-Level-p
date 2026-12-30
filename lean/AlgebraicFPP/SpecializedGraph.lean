import AlgebraicFPP.PolynomialRelation
import ClassicalFPP.PairProducts
import ClassicalFPP.RationalPointSeparation

/-! The specialized graph of a family of intertwining operators. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open ClassicalFPP.PolynomialRelation (specialize constant_mem affine_mem linear_mem equation)

namespace ClassicalFPP.Representations

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (X Y : Representations.{u} P)

/-- A family of intertwiners on an infinite set of parameters determines
a joint submodule of the product at zero. Constant pairs and linear
equations common to the regular graphs persist at zero. The operators
themselves need not have limits. -/
theorem exists_specialized_graph
    (hB : AlgebraicPointsSeparate B)
    (D : Set ℂ) (hD : D.Infinite)
    (F : ∀ t : ℂ, t ∈ D → X.V →ₗ[ℂ] Y.V)
    (hK : ∀ t ht, (F t ht).rTensor B ∘ₗ X.coact = Y.coact ∘ₗ F t ht)
    (a : g → Module.End ℂ X.V) (b : g → Module.End ℂ Y.V)
    (hLie : ∀ t ht A x, F t ht (X.action A x + t • a A x) =
      Y.action A (F t ht x) + t • b A (F t ht x)) :
    ∃ (W : Representations.{u} P) (i : W ⟶ X) (j : W ⟶ Y),
      (∀ x y, (∀ t ht, F t ht x = y) → ∃ w, linearMap i w = x ∧ linearMap j w = y) ∧
      (∀ (U : Type u) [AddCommGroup U] [Module ℂ U] (p : X.V →ₗ[ℂ] U) (q : Y.V →ₗ[ℂ] U),
        (∀ t ht x, p x = q (F t ht x)) → ∀ w, p (linearMap i w) = q (linearMap j w)) ∧
      (∀ w z, linearMap i w = linearMap i z → linearMap j w = linearMap j z → w = z) := by
  let Z := productPair X Y
  let u := linearMap (productFst X Y)
  let v := linearMap (productSnd X Y)
  let L := fun t ht ↦ ((F t ht).comp u - v).ker
  have mem (t : ℂ) (ht : t ∈ D) (z : Z.V) :
      z ∈ L t ht ↔ F t ht (u z) = v z := sub_eq_zero
  let S := specialize D L
  have hS (k : B →ₐ[ℂ] ℂ) (z : Z.V) (hz : z ∈ S) : atPoint k Z.coaction z ∈ S := by
    refine linear_mem D L (atPoint k Z.coaction) ?_ z hz
    intro t ht w hw
    have hu : atPoint k X.coaction (u w) = u (atPoint k Z.coaction w) :=
      atPoint_natural k u (morphism_intertwines (productFst X Y)).2.symm w
    have hv : atPoint k Y.coaction (v w) = v (atPoint k Z.coaction w) :=
      atPoint_natural k v (morphism_intertwines (productSnd X Y)).2.symm w
    rw [mem, ← hu, ← hv, ← atPoint_natural k (c := X.coaction) (d := Y.coaction) (F t ht) (hK t ht),
      (mem t ht w).mp hw]
  have hstable (A : g) (z : Z.V) (hz : z ∈ S) : Z.action A z ∈ S := by
    refine affine_mem D L (Z.action A) ((a A).prodMap (b A)) ?_ z hz
    intro t ht w hw
    apply (mem t ht _).mpr
    change F t ht (X.action A (u w) + t • a A (u w)) = Y.action A (v w) + t • b A (v w)
    rw [hLie, (mem t ht w).mp hw]
  let _ := Z.coaction
  let R : StableSubmodule Z :=
    ⟨subcomoduleOfAlgebraicPoints hB Z.coaction S hS, hstable⟩
  let r : R.asGK ⟶ Z := ofMap R.inclusion R.inclusion_intertwines
  refine ⟨R.asGK, r ≫ productFst X Y, r ≫ productSnd X Y, ?_, ?_, ?_⟩
  · intro x y h
    have hz : (x, y) ∈ S := constant_mem D L (x, y) (fun t ht ↦ (mem t ht _).mpr (h t ht))
    exact ⟨(⟨(x, y), hz⟩ : R.carrier), rfl, rfl⟩
  · intro U _ _ p q he w
    refine equation D L hD (p.comp u) (q.comp v) ?_ (R.inclusion w) w.property
    intro t ht z hz
    exact (he t ht (u z)).trans (congrArg q ((mem t ht z).mp hz))
  · intro w z h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)

end ClassicalFPP.Representations
