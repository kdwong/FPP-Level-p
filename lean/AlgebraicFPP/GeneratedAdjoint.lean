import AlgebraicFPP.GeneratedBilinear
import AlgebraicFPP.CartanInclusionReal

/-! Compatibility of two representations on a generated compact group.
The adjoint representation determines the acting element modulo the centre. -/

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

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B₀)
variable (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) g) (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (a : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → g)

include hp in
theorem tangent_adjoint (f : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hf : Function.Injective f)
    (ha : letI := c; ∀ D : 𝔨, ∀ x : g, lieAction g D x = ⁅a D, x⁆)
    (hd : letI := d; ∀ D ∈ S, lieAction V D = f (a D))
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) (y : g)
    (he : letI := d; lieAction V (coordinateTangentMap (restrict S) E) = f y) :
    y = a (coordinateTangentMap (restrict S) E) := by
  letI := c
  letI := d
  have hh (x z : g) (v : V) :
      f x (f z v) = f ⁅x,z⁆ v + f z (f x v) := by
    rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,sub_add_cancel]
  have h₀ (D : 𝔨) (hD : D ∈ S) (z : g) (v : V) :
      lieAction V D (f z v) = f (lieAction g D z) v + f z (lieAction V D v) := by
    rw [ha,hd D hD]
    exact hh _ _ _
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
    (LieAlgebra.center_eq_bot (R := ℂ) (L := g))
  ext z
  have had (x : g) : LieDerivation.ad ℂ g x z = ⁅x, z⁆ :=
    (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℂ) x) z).trans
      (LieAlgebra.ad_apply ℂ g x z)
  rw [had,had]
  apply hf
  apply LinearMap.ext
  intro v
  have h := tangent_bilinear hp S c d d f.toLinearMap h₀ E z v
  change lieAction (B := B₀) V _ (f z v) = f (lieAction (B := B₀) g _ z) v +
    f z (lieAction (B := B₀) V _ v) at h
  rw [ha,he,hh] at h
  exact add_right_cancel h

end ClassicalFPP.CompactFactor
