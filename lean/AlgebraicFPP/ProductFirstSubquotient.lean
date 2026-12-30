import AlgebraicFPP.Symplectic.LieTensorProjection
import AlgebraicFPP.Symplectic.ExteriorProjection
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! An irreducible first factor of an algebraic subquotient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations SectionFour RationalComodule
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [W : S.Presentation]

private theorem first_exterior_action
    (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (M : Representations.{0} P) (Y : Representations.{0} S)
    (x : g) (v : M.V ⊗[ℂ] Y.V) :
    (productPairTensor P S hK M Y).action (x,0) v = (M.action x).rTensor Y.V v :=
  AlgebraicProduct.first_action (P := P) (Q := S) (X := productPairTensor P S hK M Y)
    hK M Y LinearMap.id (intertwines_id (productPairTensor P S hK M Y)) x v

private theorem nontrivial_tensor {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (hu : Nontrivial U) (hv : Nontrivial V) :
    Nontrivial (U ⊗[ℂ] V) := by
  letI := hu
  letI := hv
  exact (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right ℂ U).mpr hv

/-- If a subquotient of an exterior product is itself an exterior
product with irreducible first factor, its first factor is a subquotient
of the corresponding original module. The second factors can differ. -/
theorem Representations.first_of_exterior_subquotient
    (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (X M : Representations.{0} P) (U Y : Representations.{0} S)
    (hX : X.IsIrreducible) (hU : Nontrivial U.V)
    (hs : Representations.IsSubquotient (productPairTensor P S hK X U)
      (productPairTensor P S hK M Y)) :
    Representations.IsSubquotient X M := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  let j : g → g × h := fun x ↦ (x,0)
  let Z := productPairTensor P S hK X U
  let N := productPairTensor P S hK M Y
  let T : (X.V ⊗[ℂ] U.V) →ₗ[ℂ] Z.V := LinearMap.id
  let E : N.V →ₗ[ℂ] M.V ⊗[ℂ] Y.V := LinearMap.id
  have ha (x : g) (v : X.V) (w : U.V) :
      T (X.action x v ⊗ₜ[ℂ] w) = Z.action (j x) (T (v ⊗ₜ[ℂ] w)) :=
    (first_exterior_action hK X U x (v ⊗ₜ[ℂ] w)).symm
  have ht : Function.Bijective T := Function.bijective_id
  have hi : Function.Injective E := Function.injective_id
  have hn : Nontrivial Z.V := by
    obtain ⟨a,b,h⟩ := (nontrivial_tensor hX.1 hU).exists_pair_ne
    exact ⟨T a,T b,fun he ↦ h (ht.1 he)⟩
  have hL (x : g) (v : N.V) : E (N.action (j x) v) = (M.action x).rTensor Y.V (E v) :=
    first_exterior_action hK M Y x v
  have h₁ := @Representations.tensor_first_subquotient
    (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (ℂ ⊗[ℝ] A) (g × h) g U.V
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (productPairCoordinates P S) inferInstance P R inferInstance inferInstance
  exact @h₁ Z X j T ht ha inferInstance R.separates hk hX hn N M hs Y.V
    inferInstance inferInstance E hi hL

end ClassicalFPP
