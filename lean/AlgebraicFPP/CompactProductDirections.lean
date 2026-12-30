import AlgebraicFPP.CompactFirstMap
import ClassicalFPP.SectionFourProductRealConjugation
import ClassicalFPP.ProductCoordinateTangentEquiv

/-! Compact tangent spaces and restriction in a direct product. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactFactor
open RationalComodule SectionFour
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  {E : Type} [CommRing E] [HopfAlgebra ℝ E]
  {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (S : GKCoordinates (ℂ ⊗[ℝ] E) h)

local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)

theorem product_compact_iff (v : g × h) :
    v ∈ LinearMap.range (productPairCoordinates P S).inclusion.toLinearMap ↔
      v.1 ∈ LinearMap.range P.inclusion.toLinearMap ∧
      v.2 ∈ LinearMap.range S.inclusion.toLinearMap := by
  let t := productCoordinateTangentEquiv A E
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨(t x).1,rfl⟩,⟨(t x).2,rfl⟩⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  obtain ⟨z,hz⟩ := t.surjective (x,y)
  change t z = (x,y) at hz
  refine ⟨z,?_⟩
  change (P.inclusion (t z).1,S.inclusion (t z).2) = v
  rw [hz]
  exact Prod.ext hx hy

theorem restriction_first_surjective (T : GKCoordinates (ℂ ⊗[ℝ] B) g)
    (r : GKCoordinates.CompactRestriction P T) (hr : Function.Surjective r.coordinate) :
    Function.Surjective (productPairCoordinates_restrictFirst P S r).coordinate :=
  onFirst_surjective E r.coordinate hr

private theorem real_tangent (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (hf : ∀ z, f ((CoordinateConjugation.complexification A).equiv z) =
      (CoordinateConjugation.complexification B).equiv (f z))
    (X : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :
    coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] B) f
      ((CoordinateConjugation.complexification B).tangent X) =
    (CoordinateConjugation.complexification A).tangent
      (coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] B) f X) := by
  have h := coordinateTangentMap_conjugation_of_intertwines
    (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] B)
  have h := h f
  have h := h (CoordinateConjugation.complexification A)
  have h := h (CoordinateConjugation.complexification B)
  exact h hf X

theorem first_conjugation (X : AlgebraicGroupLieAlgebra ℂ (J)) :
    (productCoordinateTangentEquiv A E
      ((CoordinateConjugation.complexification (A ⊗[ℝ] E)).tangent X)).1 =
    (CoordinateConjugation.complexification A).tangent (productCoordinateTangentEquiv A E X).1 := by
  rw [productCoordinateTangentEquiv_fst, productCoordinateTangentEquiv_fst]
  have h := real_tangent (A := A) (B := A ⊗[ℝ] E)
  have h := h (productCoordinateInl A E)
  have h := h (productCoordinateInl_conjugation A E)
  exact h X

end CompactFactor

end ClassicalFPP
