import ClassicalFPP.OrdinarySplitCharacterFromInvariantProjection

/-! The split quotient for a Cartan Levi. The quotient by the compact
Lie algebra includes precisely the directions available for translation. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.OrdinaryInduction

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L)


abbrev splitQuotient (L : GKCoordinates B l) :=
  l ⧸ LinearMap.range L.inclusion.toLinearMap

def splitDataOfCartan
    (hs : Function.Surjective N.parabolicData.projection)
    (hb : ∀ x y : l, ⁅x,y⁆ = 0)
    (ha : ∀ x : l, L.adjoint.coact x = x ⊗ₜ[ℂ] (1 : B)) :
    SplitData N (splitQuotient L) := by
  let U := LinearMap.range L.inclusion.toLinearMap
  let q := U.mkQ
  let π := N.parabolicData.projection
  refine splitDataOfInvariantProjection N (q.comp π.toLinearMap)
    (U.mkQ_surjective.comp hs) ?_ ?_ ?_
  · intro x y
    change q (π ⁅x,y⁆) = 0
    rw [π.map_lie,hb,map_zero]
  · intro x
    have h := LinearMap.congr_fun N.parabolicData.projection_adjoint x
    simp only [LinearMap.comp_apply] at h
    rw [LinearMap.rTensor_comp_apply]
    exact (congrArg (q.rTensor B) h).trans (by rw [ha,LinearMap.rTensor_tmul] <;> rfl)
  · intro D
    change q (π (N.parabolicData.parabolicPair.inclusion D)) = 0
    have h : π (N.parabolicData.parabolicPair.inclusion D) = L.inclusion D :=
      DFunLike.congr_fun N.parabolicData.projection_inclusion D
    rw [h]
    exact (Submodule.Quotient.mk_eq_zero U).mpr ⟨D,rfl⟩

end ClassicalFPP.OrdinaryInduction
