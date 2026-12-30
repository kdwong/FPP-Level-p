import ClassicalFPP.SectionEightComponentRestrictionLowest
import ClassicalFPP.SectionEightInducedPacket
import AlgebraicFPP.OrdinarySeriesRestriction

/-! The relative series determines the lowest-type unitary packet in each positive degree. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- The ordinary inducing series of the unitary components of
the actual relative induction. The labels on the fine blocks are
prescribed by the inducing character, independently of the choice
of a constituent in this series. -/
def RelativeSeries : Prop :=
  C.UnitaryPacketRule (fun _ _ _ Q _ V S hg a ha Z u B _ ↦
    OrdinarySeriesRestriction (C.unitaryLie V S hg a ha)
      (C.componentInclusion (Q := Q) S a) Z u B)

theorem induced_of_relative_series (hD : D.HasKillingNorm) (K : CompactRealization A)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)
    (h : C.RelativeSeries) : C.InducedPacketComparison := by
  unfold InducedPacketComparison UnitaryPacketRule
  intro m hm hp F' F i j k l Q' R' Q R U V N
  dsimp only
  intro hf hg T Z φ θ ξ hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch
  obtain ⟨A',g',r,s,t,u,M,R₁,G,E,X,std,cls,hi',hs,J,hJ,hj⟩ :=
    h (m := m) (hm := hm) (hp := hp) U V N hf hg T Z φ θ ξ
      hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch
  refine ⟨A',g',r,s,t,u,M,R₁,G,E,X,std,cls.summand std,hi',hs,?_,J,hJ,hj⟩
  rw [hwt]
  exact C.lowest_of_component_map V (Sites.ofWeight m hm hp) hg a ha hD K hk p hr
    Z hi hc θ ξ h₀ (C.shifted_lowest_at_component V ξ hm hp hξ) _ E std.1 X hi' J hJ hj

end StarCoordinates

end ClassicalFPP.SectionEight
