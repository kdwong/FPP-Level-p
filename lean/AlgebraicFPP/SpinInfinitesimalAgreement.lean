import SharedGK.Modules.Basic
import AlgebraicFPP.SpinAgreementRotations
import AlgebraicFPP.SpinContinuousCoefficients
import AlgebraicFPP.OneParameterAgreement
import AlgebraicFPP.RealOneParameterAction

/-! Simultaneous compact equivariance follows from the differential identities
on coordinate rotations, both for a rational action and for its dual. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open CompactFactor RationalComodule Langlands.LinearAlgebraicGroups
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (K : ABPTV.CompactRealization A)
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

open Variation

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  (σ : Representation ℂ (spinProduct n c) W)

def spinAgreement (ρ : Representation ℂ K.K V) (σ : Representation ℂ (spinProduct n c) W)
    (f : W →ₗ[ℂ] V) : Subgroup (K.K × spinProduct n c) :=
  (agreement σ ρ f).comap ((MonoidHom.snd _ _).prod (MonoidHom.fst _ _))

theorem spinAgreement_closed {ρ : Representation ℂ K.K V}
    (hρ : ContinuousCoefficients ρ) (hσ : ContinuousCoefficients σ) (f : W →ₗ[ℂ] V) :
    IsClosed (spinAgreement K ρ σ f : Set (K.K × spinProduct n c)) :=
  (agreement_closed hσ hρ f).preimage
    (show Continuous (fun z : K.K × spinProduct n c ↦ (z.2,z.1)) from
      continuous_snd.prodMk continuous_fst)

theorem spinAgreement_of_derivative (f : W →ₗ[ℂ] V) (hc : ContinuousCoefficients σ)
    (hf : ∀ i w, Derivative (fun t ↦ f (σ (spinRotation i t) w))
      (infinitesimal a (D i) (f w))) :
    ContainsCompactRotations K D
      (spinAgreement K ((pointRepresentation a).comp K.complexPoints) σ f) := by
  refine ⟨spinAgreement_closed K σ (continuous_real_action K a) hc f,?_,?_⟩
  · intro k hk w
    change f (σ 1 w) = pointRepresentation a (complexPointHom A (K.point k)) (f w)
    rw [hk,map_one,map_one,map_one,End.one_apply,End.one_apply]
  · intro i Z hZ t k hk w
    change f (σ (spinRotation i t) w) =
      pointRepresentation a (complexPointHom A (K.point k)) (f w)
    rw [hk]
    exact intertwines_real_groups (realOrbit a Z) (fun s ↦ σ (spinRotation i s))
      (infinitesimal a (D i)) f (realOrbit_zero a Z) (by rw [spinRotation_zero,map_one])
      (hZ.realOrbit_add a) (fun s u ↦ by rw [spinRotation_add,map_mul])
      (hZ.realOrbit_derivative a) (hf i) t w

theorem spinAgreement_of_dual_derivative (f : W →ₗ[ℂ] Dual ℂ V)
    (hc : ContinuousCoefficients σ)
    (hf : ∀ i w, Derivative (fun t ↦ f (σ (spinRotation i t) w))
      ((-(infinitesimal a (D i)).dualMap) (f w))) :
    ContainsCompactRotations K D
      (spinAgreement K (Representation.dual ((pointRepresentation a).comp K.complexPoints)) σ f) := by
  have hdual (k : K.K) :
      Representation.dual ((pointRepresentation a).comp K.complexPoints) k =
        (pointRepresentation a).dual (complexPointHom A (K.point k)) := by
    rw [Representation.dual_apply,Representation.dual_apply]
    change Module.Dual.transpose (R := ℂ) (pointRepresentation a (K.complexPoints k⁻¹)) =
      Module.Dual.transpose (R := ℂ) (pointRepresentation a ((K.complexPoints k)⁻¹))
    rw [map_inv]
  refine ⟨spinAgreement_closed K σ (continuous_real_action K a).dual hc f,?_,?_⟩
  · intro k hk w
    change f (σ 1 w) = Representation.dual ((pointRepresentation a).comp K.complexPoints) k (f w)
    rw [hdual, hk,map_one,map_one,map_one,End.one_apply,End.one_apply]
  · intro i Z hZ t k hk w
    change f (σ (spinRotation i t) w) =
      Representation.dual ((pointRepresentation a).comp K.complexPoints) k (f w)
    rw [hdual, hk,← hZ.dualOrbit_eq a t]
    exact intertwines_real_groups (dualOrbit a Z) (fun s ↦ σ (spinRotation i s))
      (-(infinitesimal a (D i)).dualMap) f (dualOrbit_zero a Z)
      (by rw [spinRotation_zero,map_one]) (hZ.dualOrbit_add a)
      (fun s u ↦ by rw [spinRotation_add,map_mul])
      (hZ.dualOrbit_derivative a) (hf i) t w

end ClassicalFPP.SectionSeven.Axes
