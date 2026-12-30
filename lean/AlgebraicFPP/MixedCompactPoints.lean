import ClassicalFPP.SectionThreeAlgebraicMixedPairing
import ClassicalFPP.RealPointHermitianAlgebraic

/-! Mixed invariant pairings on two rational compact modules. -/

noncomputable section

open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option maxHeartbeats 350000

/-- A sesquilinear pairing between two different compact modules extends
from a separating family of fixed points to every complex point. There
is no symmetry or nondegeneracy assumption. -/
theorem mixed_at_complexPoints_of_fixedPoints
    {B V W K : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (γ : CoordinateConjugation B) (c : TauCeti.Comodule ℂ B V)
    (d : TauCeti.Comodule ℂ B W) (b : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (ε : K → WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hfixed : ∀ k, γ.point (ε k) = ε k)
    (hreal : ∀ k v w,
      b (atPoint (ε k).ofConv c v) (atPoint (ε k).ofConv d w) = b v w)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v : V) (w : W) :
    b (atPoint (γ.point p).ofConv c v) (atPoint p.ofConv d w) = b v w := by
  have hB : AlgebraicPointsSeparate B := fun a z h ↦ hsep a z (fun k ↦ h (ε k).ofConv)
  let b' := (b.comp (LinearMap.fst ℂ V W)).compl₂ (LinearMap.snd ℂ V W)
  let e := LinearMap.inl ℂ V W
  let f := LinearMap.inr ℂ V W
  let a := mixedEvaluationCoefficient γ hB c d e f b' v w
  have he (q : WithConv (B →ₐ[ℂ] ℂ)) :
      q.ofConv a = b (atPoint (γ.point q).ofConv c v) (atPoint q.ofConv d w) :=
    mixedEvaluationCoefficient_atPoint γ hB c d e f b' q v w
  have ha : a = algebraMap ℂ B (b v w) := by
    apply hsep
    intro k
    exact (he (ε k)).trans (by rw [hfixed k, hreal k, AlgHom.commutes] <;> rfl)
  exact (he p).symm.trans (by rw [ha, AlgHom.commutes] <;> rfl)

end ClassicalFPP.RationalComodule
