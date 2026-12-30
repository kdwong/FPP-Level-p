import AlgebraicFPP.Symplectic.CompactUnitSpan
import ClassicalFPP.CompactBottomCartan
import ClassicalFPP.RationalConnectedIntertwiners

/-! Recognition of a compact type on matrix units. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.LeviCompactType
open RationalComodule PolarRestriction

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- Let the compact group be connected. Suppose that matrix units span
the tangent algebra and act on a nonzero vector by the same scalars as
on a given compact type. Then that type occurs. -/
theorem occurs_of_scalar_units (τ : LeviCompactType B) (W : Representations.{u} P)
    (hp : AlgebraicPointsSeparate B) (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1)
    (w : W.V) (hw : w ≠ 0)
    (m : AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] Matrix I I ℂ) (hm : Function.Injective m)
    (h : letI := τ.action
      ∀ X i k, m X i k ≠ 0 → ∃ Y, ∃ z : ℂ, m Y = single i k 1 ∧
        (∀ v, lieAction (B := B) (Fin τ.dim → ℂ) Y v = z • v) ∧
        W.action (P.inclusion Y) w = z • w) :
    τ.Occurs W.coaction := by
  letI := τ.action
  letI := W.coaction
  let V := Fin τ.dim → ℂ
  letI : Nontrivial V := τ.simple.1
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  let f : V →ₗ[ℂ] W.V := (LinearMap.toSpanSingleton ℂ W.V w).comp (LinearMap.proj i)
  have hn : f ≠ 0 := by
    intro hz
    have h0 : u i • w = 0 := LinearMap.congr_fun hz u
    exact (smul_ne_zero hi hw) h0
  let d := lieAction (B := B) V
  have hL (X : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
      f (d X v) = lieAction W.V X (f v) := by
    let a := f.comp (d.toLinearMap.flip v)
    let b := (lieAction (B := B) W.V).toLinearMap.flip (f v)
    refine agree_on_matrix_units m hm a b X ?_
    intro j k hj
    obtain ⟨Y,z,hY,hv,hw'⟩ := h X j k hj
    refine ⟨Y,hY,?_⟩
    change f (lieAction V Y v) = lieAction W.V Y (f v)
    have hy : lieAction W.V Y w = z • w := by
      rw [W.differential] at hw'
      exact hw'
    rw [hv,map_smul]
    change z • (v i • w) = lieAction W.V Y (v i • w)
    rw [map_smul,hy,smul_comm]
  exact ⟨⟨f,colinear_of_lieIntertwining_of_connected hp hc f hL⟩,hn⟩

end ClassicalFPP.LeviCompactType
