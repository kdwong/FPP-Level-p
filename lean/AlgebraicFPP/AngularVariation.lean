import SharedGK.Modules.Basic
import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.AbelianOrdinaryProjection
import AlgebraicFPP.RegularCentralizerPoint
import AlgebraicFPP.AngularOpposition
import AlgebraicFPP.RegularSplitData
import AlgebraicFPP.RegularSplitCartan

/-! A split Cartan has no nonzero compact directions.
In particular the principal-series parameters vary in every root direction. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction OrdinaryInduction.Angular SectionSix ABPTV InnerConjugacy
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)

local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g

variable (H : ℂ ⊗[ℝ] g) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "M" => splitLevi P H
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

def cartanToLevi (hc : C.positiveElement.val = H) : C.h →ₗ[ℂ] (Z) :=
  C.h.incl.toLinearMap.codRestrict (Z).toSubmodule (by
    intro Y
    have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
    exact (regular_centralizer C.h hreg _).mp Y.property)

/-- The functional on the Cartan obtained by restriction of a split
parameter through the actual quotient of the inducing Levi. -/
def splitVariation (hc : C.positiveElement.val = H) : Dual ℂ (a) →ₗ[ℂ] Dual ℂ C.h :=
  ((pr).comp (cartanToLevi H C hc)).dualMap

theorem splitVariation_apply (hc : C.positiveElement.val = H) (μ : Dual ℂ (a)) (Y : C.h) :
    splitVariation P H C hc μ Y = μ ((pr) (cartanToLevi H C hc Y)) := rfl

include hc in
theorem split_varies (hs : ∀ Y : C.h, (θ) Y.val = -Y.val) :
    Varies C (splitVariation P H C hc) := by
  intro i
  let Y := Angular.coroot C i
  let U := cartanToLevi H C hc Y
  by_contra! h
  have hz : (pr) U = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℂ _).mp h
  have hm : U ∈ LinearMap.range (M).inclusion.toLinearMap := by
    rw [← Submodule.ker_mkQ (LinearMap.range (M).inclusion.toLinearMap)]
    exact hz
  obtain ⟨D,hD⟩ := hm
  have hk : U.val ∈ P.k := by
    rw [← hD, ← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact ⟨_,rfl⟩
  have he : (θ) Y.val = Y.val :=
    (cartan_compact_iff_complexTheta_fixed P _).mp hk
  have he' : -Y = Y := Subtype.ext ((hs Y).symm.trans he)
  have hh := congrArg (Angular.root C i) he'
  rw [map_neg, show Angular.root C i Y = 2 from root_coroot C i] at hh
  norm_num at hh

include hc in
theorem split_angular_action (hs : ∀ Y : C.h, (θ) Y.val = -Y.val)
    (X : Z) : (θ) X.val = -X.val := by
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  exact hs ⟨X.val,(regular_centralizer C.h hreg _).mpr X.property⟩

end ClassicalFPP.OrdinaryGrading
