import ClassicalFPP.SectionFourPlaneDiscreteRationalModule
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import ClassicalFPP.WeaklyGoodRealization

/-! Irreducibility of the full rational plane discrete series, obtained
from the existing Cartan, ladder and reflection irreducibility theorem. -/

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "V" => planeDiscreteCarrier

/-- The module for the entire rational orthogonal-plane pair is
irreducible, including the reflection interchanging the two strings. -/
theorem planeDiscreteRationalModule_irreducible (k : ℕ) (hk : 0 < k) :
    (planeDiscreteRationalModule k hk).IsIrreducible := by
  letI := planeDiscreteRationalCompact k hk
  unfold Representations.IsIrreducible
  rw [planeDiscreteRationalModule_coaction]
  change Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ O V,
    (∀ X v, v ∈ S → planeDiscreteLieAction k X v ∈ S) → S = ⊥ ∨ S = ⊤
  refine ⟨inferInstance, ?_⟩
  intro S hS
  by_cases hzero : S = ⊥
  · exact Or.inl hzero
  right
  apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
  apply planeDiscreteJointIrreducible k hk S.toSubmodule
  · intro v hv
    change planeDiscreteH k v ∈ S
    simpa only [planeDiscreteLieAction_H k] using hS planeH v hv
  · intro v hv
    change planeDiscreteE k v ∈ S
    simpa only [planeDiscreteLieAction_E k] using hS planeE v hv
  · intro v hv
    change planeDiscreteF k v ∈ S
    simpa only [planeDiscreteLieAction_F k] using hS planeF v hv
  · intro v hv
    have hr := S.rid_lTensor_coact_mem planeOrthogonalReflectionPoint.toLinearMap hv
    change atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalCompact k hk) v ∈ S
      at hr
    rw [planeDiscreteRationalCompact_reflection k hk] at hr
    exact hr
  · exact TauCeti.Subcomodule.ne_bot_iff.mp hzero

end ClassicalFPP.SectionFour.RealPlane
