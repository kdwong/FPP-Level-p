import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOrdinaryExchange
import AlgebraicFPP.GenericOppositeOrder

/-! The opposite ordering at every point of a split principal series. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
open Langlands.HarishChandra CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
set_option quotPrecheck false
set_option autoImplicit false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L) (K : CompactRealization A₀)

local notation "q" => N.parabolicData.parabolic
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven

open ClassicalFPP.SectionThree
include K in
theorem genericOrder_of_one_cartan_exchange (h : CartanEquivariant P)
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hex : ∃ (h₀ : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
      (hq : (q) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)),
      N.HasRegularExchange Z S h₀ Y hy hq) :
    GenericOrder (M ν) (twisted h (M (-ν))) := by
  obtain ⟨_,Y,hy,hq,he⟩ := hex
  exact N.genericOrder_of_cartan_comparison Z K S ν h hspan hinter
    (N.regular_cartan_comparison_of_exchange Z S ν h Y hy hq he)

theorem genericOrder_from_twist (h : CartanEquivariant P)
    (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (q) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (ho : GenericOrder (M ν) (twisted h (M (-ν)))) :
    GenericOrder (M ν) (N.splitOpposite Z S h Y hy hq ν) := by
  obtain ⟨e⟩ := N.splitOpposite_iso Z S h Y hy hq ν
  exact ho.congr (Iso.refl _) e

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option Elab.async false
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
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


open SectionThree
variable (F : Representations.{0} (splitLevi P H))
  (ν : Module.Dual ℂ (splitQuotient (splitLevi P H)))

local notation "I" μ:max => ((N).parameterFunctor ((S).character μ) P.preservesBracket).obj F

/-- In the regular split setting the change of order at the prescribed
parameter follows from the angular comparison. There is no regularity
assumption on the infinitesimal character or on the inducing parameter. -/
theorem genericOrder_of_split (h : CartanEquivariant P)
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : ∀ U v, F.action U v = 0) :
    GenericOrder (I ν) (twisted h (I (-ν))) := by
  exact (N).genericOrder_of_one_cartan_exchange F K (S) ν h
    (split_induction_sum P H K hP hr hp) (split_induction_tangent P H K hP hr hp)
    (regular_split_exchange P H K hP hr hp C hc (split_cartan_neg_of_centralizer P H hp C hc hz) F hF)

/-- Both orders are ordinary inductions in this formulation.
The nonnegative real ray is the parameter domain of Section 3. -/
theorem genericOrder_of_split_ray
    (h : CartanEquivariant P) (Y : g) (hy : P.theta Y = -Y)
    (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (ξ : Module.Dual ℂ (a))
    (hz : ∀ U : P.k, ⁅H,U.val⁆ = 0 → U.val = 0)
    (hF : ∀ U v, F.action U v = 0) (t : Set.Ici (0 : ℝ)) :
    GenericOrder (I (ν + (t.val : ℂ) • ξ))
      ((N).splitOpposite F (S) h Y hy hq (ν + (t.val : ℂ) • ξ)) := by
  exact (N).genericOrder_from_twist F (S) (ν + (t.val : ℂ) • ξ) h Y hy hq
    (genericOrder_of_split P H K hP hr hp C hc F _ h hz hF)

end ClassicalFPP.OrdinaryGrading
