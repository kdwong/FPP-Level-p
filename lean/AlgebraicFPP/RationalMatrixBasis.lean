import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieSubmodules
import ClassicalFPP.RationalTangent

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV

variable {A I V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

/-- In the coordinates of a basis, differentiation of the transported
comodule is the ordinary matrix of the differential. -/
theorem comodule_in_basis (d : TauCeti.Comodule ℂ A V) (b : Basis I ℂ V) :
    ∃ d' : TauCeti.Comodule ℂ A (I → ℂ), letI := d
      letI := d'
      ∀ t : AlgebraicGroupLieAlgebra ℂ A,
        lieAction (I → ℂ) t = (LinearMap.toMatrix b b (lieAction V t)).toLin' := by
  letI := d
  let e := b.equivFun.symm
  letI := transport d e
  refine ⟨transport d e, fun t ↦ LinearMap.ext fun v ↦ ?_⟩
  have h : e (lieAction (I → ℂ) t v) = lieAction V t (e v) :=
    (differential_natural t (transportHom d e) v).symm
  have hc : b.equivFun (e v) = v := b.equivFun.apply_symm_apply v
  have hm : (LinearMap.toMatrix b b (lieAction V t)).toLin' (b.equivFun (e v)) =
      b.equivFun (lieAction V t (e v)) :=
    LinearMap.toMatrix_mulVec_repr b b (lieAction V t) (e v)
  rw [hc, ← h, b.equivFun.apply_symm_apply] at hm
  exact hm.symm

end ClassicalFPP.CompactFactor
