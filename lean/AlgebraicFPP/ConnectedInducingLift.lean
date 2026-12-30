import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.Symplectic.NormalizedCoefficient

/-! Lifting a Lie coefficient through the two rational adjunctions. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation]
  {L : GKCoordinates B g} [S : L.Presentation]
  {H : GKCoordinates B h} [T : H.Presentation]

/-- A Lie homomorphism into the inducing coefficient is rational
provided the compact inducing group is connected. -/
theorem intertwines_on_connected_subgroup
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (j : h →ₗ⁅ℂ⁆ g) (ji : j.comp H.inclusion = L.inclusion)
    (Y : Representations.{0} L) (W : Representations.{0} H)
    (b : Y.V →ₗ[ℂ] W.V) (hb : ∀ x v, b (Y.action (j x) v) = W.action x (b v)) :
    IntertwinesRestriction j LinearMap.id Y W b := by
  letI := T.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective H.inclusion.toLinearMap T.injective
  letI := Y.coaction
  letI := W.coaction
  refine ⟨hb,Eq.symm (colinear_of_lieIntertwining_of_connected T.separates hc b ?_)⟩
  intro D v
  have hi : j (H.inclusion D) = L.inclusion D := DFunLike.congr_fun ji D
  have he := hb (H.inclusion D) v
  rw [hi,Y.differential,W.differential] at he
  exact he

/-- A nonzero coefficient map on a joint module extends to a
nonzero map into the ordinary series on that same module. -/
theorem lift_inducing_map
    (r : GKCoordinates.CompactRestriction P L)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (j : h →ₗ⁅ℂ⁆ g) (ji : j.comp H.inclusion = L.inclusion)
    {W : Representations.{0} H} {M : Representations.{0} L} {Z : Representations.{0} P}
    {e : Z.V →ₗ[ℂ] M.V} (hM : IsCoinduced j W M)
    (he : IsZuckerman r.coordinate.toCoalgHom.toLinearMap M Z e)
    (Y : Representations.{0} P)
    (b : Y.V →ₗ[ℂ] W.V) (hb : ∀ x v, b (Y.action (j x) v) = W.action x (b v))
    (y : Y.V) (hy : b y ≠ 0) :
    ∃ F : Y.V →ₗ[ℂ] Z.V, Y.Intertwines Z F ∧ F y ≠ 0 := by
  let Y₀ := restrictCompact r Y
  have h := intertwines_on_connected_subgroup hc j ji Y₀ W b hb
  obtain ⟨ε,hε,hl⟩ := hM
  obtain ⟨G,⟨hG,hεG⟩,_⟩ := hl Y₀ b h
  obtain ⟨F,⟨hF,heF⟩,_⟩ := he.2 Y G ((restrictCompact_intertwines_iff r Y M G).mp hG)
  refine ⟨F,hF,fun hz ↦ hy ?_⟩
  change b y = 0
  have hh : ε (e (F y)) = b y :=
    (congrArg ε (LinearMap.congr_fun heF y)).trans (LinearMap.congr_fun hεG y)
  rw [← hh,hz,map_zero,map_zero]

end Representations

end ClassicalFPP
