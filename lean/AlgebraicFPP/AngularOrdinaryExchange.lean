import SharedGK.Modules.Basic
import AlgebraicFPP.AngularComparison
import AlgebraicFPP.AngularCompactRoots
import AlgebraicFPP.AngularDensity
import AlgebraicFPP.SplitInductionGeometry
import AlgebraicFPP.SplitCartanOfCentralizer

/-! Generic exchange for the split principal series with arbitrary compact coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

local notation "σ" => complexificationConjugation g

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  [ρP : P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

local notation "N" => splitInduction P H K hP hr hp
local notation "p" => (N).parabolicData.parabolic
local notation "π₀" => (N).parabolicData.projection
local notation "S" => regularSplitData P H K hP hr hp C hc
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

include hp hc in
/-- The infinitesimal condition on the compact stabilizer forces
the whole Cartan subalgebra to be split. -/
theorem split_cartan_neg_of_centralizer
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0) (Y : C.h) :
    (θ) Y.val = -Y.val := by
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  have hy := (regular_centralizer C.h hreg _).mp Y.property
  exact (cartan_noncompact_iff_complexTheta_neg (P := P) Y.val).mp
    (split_centralizer_noncompact P H hp hz ⟨Y.val,hy⟩)

/-- For an arbitrary rational coefficient, triviality of the
differential suffices for generic exchange. No multiplicity condition
on the coefficient or on its compact induction is required. -/
theorem regular_split_exchange
    (hs : ∀ Y : C.h, (θ) Y.val = -Y.val) (F : Representations.{0} (M))
    (hF : ∀ X v, F.action X v = 0) :
    ∃ (h : CartanEquivariant P) (Y : g) (hy : P.theta Y = -Y)
      (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)),
      (N).HasRegularExchange F (S) h Y hy hq := by
  have hK : Nonempty K.K := Nonempty.intro (1 : K.K)
  letI : ConnectedSpace K.K := @ConnectedSpace.mk K.K K.top inferInstance hK
  let h := cartanEquivariant_of_connected (P := P) K.connected
  obtain ⟨Y,hY,hy⟩ := real_split P H hr hp
  have hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
    rw [hY, parabolic]
  refine ⟨h,Y,hy,hq,?_⟩
  exact (N).regular_exchange_of_angular F (S) h Y hy hq C (splitVariation P H C hc)
    hF (stabilizer_separates P H)
    hs (angular_roots P H K hr hp C hc h hs) (split_varies P H C hc hs)
    (split_parabolic_character P H K hP hr hp C hc)

end ClassicalFPP.OrdinaryGrading
