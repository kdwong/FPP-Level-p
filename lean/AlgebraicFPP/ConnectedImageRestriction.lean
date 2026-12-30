import AlgebraicFPP.GeneratedSubgroupMap
import AlgebraicFPP.ConnectedCoordinateDifferential

/-! Containment of the image of a connected affine group in a closed
subgroup can be checked on tangent algebras. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A B C : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]

theorem factor_of_tangent_image [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (r : A →ₐc[ℂ] C) (hr : Function.Surjective r) (s : A →ₐc[ℂ] B)
    (hB : AlgebraicPointsSeparate B) (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (ht : ∀ D, ∃ E, coordinateTangentMap r E = coordinateTangentMap s D) :
    ∃ u : C →ₐc[ℂ] B, u.comp r = s := by
  apply SectionTen.bialgebra_factor r hr
  intro x hx
  change r x = 0 at hx
  change s x = 0
  let I := {a : A // r a = 0}
  refine zero_of_invariant_derivations hB hb (fun a : I ↦ s a.val) ?_ ?_ ⟨x,hx⟩
  · intro a
    rw [CoalgHomClass.counit_comp_apply,← CoalgHomClass.counit_comp_apply r a.val,
      a.property,map_zero]
  intro D a
  obtain ⟨E,hE⟩ := ht D
  refine ⟨⟨(coordinateTangentMap r E).val a.val,?_⟩,?_⟩
  · rw [coordinate_derivation,a.property,map_zero]
  change s ((coordinateTangentMap r E).val a.val) = D.val (s a.val)
  rw [hE,coordinate_derivation]

end ClassicalFPP.CompactFactor
