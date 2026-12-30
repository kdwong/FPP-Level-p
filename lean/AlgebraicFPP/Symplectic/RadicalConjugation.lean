import AlgebraicFPP.Symplectic.PairAntiRadical
import AlgebraicFPP.Symplectic.AntilinearInvariants

/-! The two parts of the normalized twist commute with conjugation. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}


open Representations CompactMultiplicity
namespace PairAntiEquiv
variable (E : PairAntiEquiv P Q γ) (U : LieSubalgebra ℂ g)
variable (V : LieSubalgebra ℂ g) [Module.Finite ℂ V] [Module.Finite ℂ (E.image V)]

theorem radical_trace (f : U →ₗ⁅ℂ⁆ Module.End ℂ V) (x : U) :
    LinearMap.trace ℂ (E.image V) (E.radicalAction U V f (E.sub U x)) =
      conj (LinearMap.trace ℂ V (f x)) := by
  rw [E.radicalAction_apply]
  exact (trace_det_antilinear (E.sub V) (f x) _ (fun y ↦ (Antilinear.eval (E.sub V) (E.sub V) (f x) y).symm)).1

variable [S : Q.Presentation] (c : TauCeti.Comodule ℂ B V)
    (hc : V.incl.toLinearMap.rTensor B ∘ₗ c.coact = P.adjoint.coact ∘ₗ V.incl.toLinearMap)

theorem radical_point (p : WithConv (B →ₐ[ℂ] ℂ)) (x : V) :
    E.sub V (atPoint p.ofConv c x) =
      atPoint (γ.point p).ofConv (E.radicalCoaction V c hc) (E.sub V x) := by
  apply Subtype.ext
  change E.lie (V.incl.toLinearMap (atPoint p.ofConv c x)) =
    (E.image V).incl.toLinearMap
      (atPoint (γ.point p).ofConv (E.radicalCoaction V c hc) (E.sub V x))
  rw [← atPoint_natural _ _ hc,← atPoint_natural _ _ (E.radical_adjoint _ _ hc),E.adjoint]
  rfl

theorem radical_det_point (p : WithConv (B →ₐ[ℂ] ℂ)) :
    (atPoint p.ofConv (E.radicalCoaction V c hc)).det =
      conj (atPoint (γ.point p).ofConv c).det := by
  have h := (trace_det_antilinear (E.sub V) _ _ (E.radical_point V c hc (γ.point p))).2
  rwa [γ.point_involutive] at h

theorem radical_det :
    (letI := E.radicalCoaction V c hc;
      Matrix.det (coefficientMatrix (C := B) (Module.finBasis ℂ (E.image V)))) =
      γ.equiv (letI := c;
        Matrix.det (coefficientMatrix (C := B) (Module.finBasis ℂ V))) := by
  apply S.separates
  intro p
  have he := E.radical_det_point V c hc (toConv p)
  rw [det_atPoint,det_atPoint,γ.point_apply,Complex.conj_conj] at he
  exact he

end PairAntiEquiv
end ClassicalFPP
