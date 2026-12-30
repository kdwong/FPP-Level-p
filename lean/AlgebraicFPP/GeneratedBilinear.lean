import AlgebraicFPP.GeneratedInvariants
import AlgebraicFPP.RationalHomDifferential

/-! Equivariant maps for the tangent algebra of a compact group generated
by prescribed one-parameter subgroups. -/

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

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) U) (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

include hp in
theorem tangent_intertwines (f : U →ₗ[ℂ] V)
    (h :
      letI := c
      letI := d
      ∀ D ∈ S, ∀ u, lieAction (B := B₀) V D (f u) = f (lieAction (B := B₀) U D u))
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) (u : U) :
    letI := c
    letI := d
    let T := coordinateTangentMap (restrict S) E
    lieAction (B := B₀) V T (f u) = f (lieAction (B := B₀) U T u) := by
  letI := c
  letI := d
  letI := homComodule c d hp
  have h₀ : ∀ D ∈ S, lieAction (B := B₀) (U →ₗ[ℂ] V) D f = 0 := by
    intro D hD
    apply LinearMap.ext
    intro x
    rw [hom_differential hp c d, h D hD, sub_self, LinearMap.zero_apply]
  have he := DFunLike.congr_fun (tangent_fixed S (homComodule c d hp) f h₀ E) u
  rw [hom_differential hp c d, LinearMap.zero_apply] at he
  exact sub_eq_zero.mp he

include hp in
theorem tangent_bilinear [FiniteDimensional ℂ V] (e : TauCeti.Comodule ℂ (B₀) W)
    (f : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (h :
      letI := c
      letI := d
      letI := e
      ∀ D ∈ S, ∀ u v, lieAction (B := B₀) W D (f u v) =
           f (lieAction (B := B₀) U D u) v + f u (lieAction (B := B₀) V D v))
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) (u : U) (v : V) :
    letI := c
    letI := d
    letI := e
    let T := coordinateTangentMap (restrict S) E
    lieAction (B := B₀) W T (f u v) =
      f (lieAction (B := B₀) U T u) v + f u (lieAction (B := B₀) V T v) := by
  letI := c
  letI := d
  letI := e
  letI := homComodule d e hp
  have hf (D : 𝔨) (hD : D ∈ S) (x : U) :
      lieAction (B := B₀) (V →ₗ[ℂ] W) D (f x) = f (lieAction (B := B₀) U D x) := by
    apply LinearMap.ext
    intro y
    rw [hom_differential hp d e, h D hD, add_sub_cancel_right]
  have he := DFunLike.congr_fun (tangent_intertwines hp S c (homComodule d e hp) f hf E u) v
  rw [hom_differential hp d e] at he
  exact sub_eq_iff_eq_add.mp he

end ClassicalFPP.CompactFactor
