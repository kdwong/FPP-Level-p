import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.SectionFourHomDifferential

/-! Algebraic pairs acting on the endomorphisms of a faithful compact module. -/

noncomputable section
open LieAlgebra WithConv TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g V : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : GKCoordinates A g) (c : TauCeti.Comodule ℂ A V)
  (hA : AlgebraicPointsSeparate A) (e : g ≃ₗ⁅ℂ⁆ Module.End ℂ V)
  (hi : letI := c
    ∀ D, e (P.inclusion D) = (coactComponent (tangentFunctional A D) : Module.End ℂ V))
  (hc : (e.toLinearEquiv.toLinearMap.rTensor A).comp P.adjoint.coact =
    (homComodule c c hA).coact.comp e.toLinearEquiv.toLinearMap)

include hc in
private theorem end_action (p : Points A) (X : g) :
    e (atPoint p.ofConv P.adjoint X) =
      atPoint p.ofConv c * e X * atPoint (p⁻¹).ofConv c := by
  have h := atPoint_natural (c := P.adjoint) (d := homComodule c c hA)
    p.ofConv e.toLinearEquiv.toLinearMap hc X
  exact h.symm.trans (LinearMap.ext (homComodule_atPoint c c hA p (e X)))

include hc in
private theorem end_bracket : EnvelopingCoaction.PreservesBracket P.adjoint := by
  letI := P.adjoint
  letI := tensor ℂ A g g
  let L := TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap
  have hm : (L.rTensor A).comp (tensor ℂ A g g).coact = P.adjoint.coact.comp L := by
    apply colinear_of_algebraicPoints hA (c := tensor ℂ A g g) (d := P.adjoint) L
    intro k z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul X Y =>
      rw [atPoint_tensor k P.adjoint P.adjoint X Y]
      let p := toConv k
      change ⁅atPoint p.ofConv P.adjoint X, atPoint p.ofConv P.adjoint Y⁆ =
        atPoint p.ofConv P.adjoint ⁅X,Y⁆
      apply (show Function.Injective (fun z : g ↦ e z) from e.injective)
      change e ⁅atPoint p.ofConv P.adjoint X, atPoint p.ofConv P.adjoint Y⁆ =
        e (atPoint p.ofConv P.adjoint ⁅X,Y⁆)
      rw [e.map_lie, end_action P c hA e hc p, end_action P c hA e hc p,
        end_action P c hA e hc p, e.map_lie, Ring.lie_def, Ring.lie_def]
      have hinv : atPoint (p⁻¹).ofConv c * atPoint p.ofConv c = 1 := by
        apply LinearMap.ext
        intro v
        change atPoint (p⁻¹).ofConv c (atPoint p.ofConv c v) = v
        rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
      have cancel (U : Module.End ℂ V) :
          atPoint (p⁻¹).ofConv c * (atPoint p.ofConv c * U) = U := by
        rw [← mul_assoc, hinv, one_mul]
      simp only [mul_sub, sub_mul, mul_assoc, cancel]
  intro X Y
  have h := (LinearMap.congr_fun hm (X ⊗ₜ[ℂ] Y)).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_coact, tensorCoact_tmul] at h
  exact h

include hi hc in
private theorem end_differential (D : AlgebraicGroupLieAlgebra ℂ A) (X : g) :
    LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact X) =
      ⁅P.inclusion D,X⁆ := by
  letI := c
  letI := P.adjoint
  letI := homComodule c c hA
  let f : Hom ℂ A g (Module.End ℂ V) := ⟨e.toLinearEquiv.toLinearMap,hc⟩
  have he := differential_natural D f X
  apply (show Function.Injective (fun z : g ↦ e z) from e.injective)
  change e (LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact X)) =
    e ⁅P.inclusion D,X⁆
  rw [e.map_lie,hi]
  exact he.symm.trans (LinearMap.ext (SectionFour.rationalEndomorphism_differential c hA D (e X)))

include hi hc in
private theorem end_conjugate (p : Points A) (D : AlgebraicGroupLieAlgebra ℂ A) :
    atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D) := by
  letI := c
  apply (show Function.Injective (fun z : g ↦ e z) from e.injective)
  change e (atPoint p.ofConv P.adjoint (P.inclusion D)) = e (P.inclusion (conjugateTangent p D))
  rw [end_action P c hA e hc p, hi, hi]
  let ρ := CompactHecke.comoduleAction (C := A) V
  let d := toConv (tangentFunctional A D)
  let f := toConv p.ofConv.toLinearMap
  let t := toConv (p⁻¹).ofConv.toLinearMap
  have h : ρ (toConv (tangentFunctional A (conjugateTangent p D))) = ρ f * ρ d * ρ t :=
    (congrArg ρ (tangentFunctional_conjugateTangent p D)).trans
      ((ρ.map_mul (f * d) t).trans (congrArg (· * ρ t) (ρ.map_mul f d)))
  exact h.symm

/-- The compact group acts by conjugation on the full matrix algebra.
Conjugation of the tangent inclusion follows from convolution, including
the action on the scalar matrices. -/
@[instance_reducible] def endomorphismPresentation [FiniteDimensional ℂ g]
    [Algebra.FiniteType ℂ A] (inj : Function.Injective P.inclusion)
    (red : IsLinearlyReductive.{0} A)
    (h₁ : letI := c
      ∀ D, e (P.inclusion D) = (coactComponent (tangentFunctional A D) : Module.End ℂ V))
    (h₂ : (e.toLinearEquiv.toLinearMap.rTensor A).comp P.adjoint.coact =
      (homComodule c c hA).coact.comp e.toLinearEquiv.toLinearMap) :
    P.Presentation :=
  let H := of_pair P red inj (end_bracket P c hA e h₂)
    (end_differential P c hA e h₁ h₂) (end_conjugate P c hA e h₁ h₂)
  present H P rfl rfl

end ClassicalFPP.ABPTV
