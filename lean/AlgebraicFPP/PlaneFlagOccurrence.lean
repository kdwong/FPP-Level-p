import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneCutLowest
import AlgebraicFPP.PlaneSortedOrigin
import ClassicalFPP.RationalFirstLevelTransport

/-! Simultaneous transfer of occurrence and lowestness in ordinary
induction for all orders of the planes, including singular points. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
variable [MeasurableSpace K.K] [BorelSpace K.K]
variable (F : PlaneFlags P M U r)



include K in
theorem occurs (d a : Grade r) (u t : Ray) (X : Representations.{0} P.pairCoordinates)
    (hi : IsSubquotient X (F.member Z ν ξ u d)) (ho : μ.Occurs X.coaction) :
    μ.Occurs (F.member Z ν ξ t a).coaction := by
  let _ := (F.member Z ν ξ u d).coaction
  let _ := (F.member Z ν ξ t a).coaction
  obtain ⟨f,hf,_⟩ := (F.flag d).compact_change_order (F.flag a) P.preservesBracket
    (F.character ν ξ d u) (F.character ν ξ a t) Z (F.compact d a) (F.meets d) (F.meets a)
    ((F.split d).compact_trivial _) ((F.split a).compact_trivial _)
  apply (compactType_occurs_iff_of_bijectiveRationalHom (F.member Z ν ξ u d).coaction
    (F.member Z ν ξ t a).coaction f hf μ).mp
  exact (compactType_occurs_iff_point_occurs K.complexPoints K.separating μ _).mpr
    (occurs_in_source K.complexPoints K.separating K.regular μ hi ho)

#print axioms occurs


variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
    (D₀ : BottomLayerCartan D Q)
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)
    (G : PlaneFlags P M U (rank α β))
    {W : Type} [AddCommGroup W] [Module ℂ W]

include K D₀ in
theorem lowest (a d : Grade (rank α β)) (X : Representations.{0} P.pairCoordinates)
    (hi : IsSubquotient X (G.member Z ν ξ origin d)) (ho : μ.Occurs X.coaction)
    (hZ : FiniteTypeMultiplicities Z.coaction) (hcoord : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial e.dualBasis))
    (S : PositiveStrings C.fit e C.degree T (G.flag a).parabolicData.compact.coordinate
      Z.coaction W) :
    D.IsLowest (G.member Z ν ξ origin a).coaction μ :=
  C.lowest D₀ (G.flag a) Z (G.character ν ξ a origin) e T hcoord hz
    ((G.split a).compact_trivial _) (G.determines Z ν ξ hZ a origin)
    (G.occurs Z ν ξ K d a origin origin X hi ho) hμ S

#print axioms lowest
end PlaneFlags
end ClassicalFPP.SectionSeven
