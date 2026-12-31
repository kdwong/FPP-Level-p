import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDetectKernel
import AlgebraicFPP.PlaneClosedImage

/-! A closed immersion criterion for the diagonal orthogonal compact factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionFour

variable {A₀ B C : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
local notation "A" => ℂ ⊗[ℝ] A₀
variable (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hc : ∀ a : ℂ ⊗[ℝ] A₀, a*a = a → a = 0 ∨ a = 1)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : Regular r) (hb : AlgebraicPointsSeparate B)
  (hB : IsLinearlyReductive.{0} B)
  (w : C →ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) (hw : Function.Surjective (r.comp w))


include hs hc ha hr hb hB hw in
/-- Suppose the source group is connected and the tangent map is
injective. It is enough to check closed immersion on a regular subgroup. -/
theorem closed_of_regular [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (hd : Function.Injective (coordinateTangentMap w)) : Function.Surjective w := by
  let d : TauCeti.Comodule ℂ C C := inferInstance
  let c := corestrictRationalComodule w.toCoalgHom d
  let _ := c
  have he (D : AlgebraicGroupLieAlgebra ℂ (A)) :
      lieAction C D = (coordinateTangentMap w D).val.toLinearMap := by
    rw [← regular_lieAction_eq_derivation]
    apply LinearMap.ext
    intro a
    change LinearMap.tensorComponent (tangentFunctional (A) D)
      (TensorProduct.map LinearMap.id w.toCoalgHom.toLinearMap (d.coact a)) =
      LinearMap.tensorComponent (tangentFunctional C (coordinateTangentMap w D)) (d.coact a)
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply,coordinateTangentMap_functional]
  have hi : Function.Injective (lieAction (B := A) C) := by
    intro a b h
    rw [he,he] at h
    exact hd (Subtype.ext (Derivation.ext (fun x ↦ LinearMap.congr_fun h x)))
  apply closed_of_kernel w hs hc
  intro p hp
  apply kernel_detected hs hc ha r hr hb hB w hw c hi p _ hp
  apply LinearMap.ext
  intro a
  change atPoint p.ofConv c a = a
  rw [pairCoordinate_corestrict_atPoint w d,hp,atPoint_convOne]

#print axioms closed_of_regular
end ClassicalFPP.ABPTV.InvariantDifferentials
