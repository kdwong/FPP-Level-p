import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedNorm
import AlgebraicFPP.PlaneFlagOccurrence

/-! The orientation in the discrete coefficient agrees with the
orientation of the prescribed lowest type. -/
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
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
    (D₀ : BottomLayerCartan D Q)
    (e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
    (T : SpinTorus D e)
    (G : PlaneFlags P M U (rank α β))
    {W : Type} [AddCommGroup W] [Module ℂ W]

variable (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
local notation "B₁" => signedAxes e o
local notation "T₁" => T.reorient (axisFlips o)


include K D₀ in
theorem oriented_lowest (a d : Grade (rank α β)) (X : Representations.{0} P.pairCoordinates)
    (hi : IsSubquotient X (G.member Z ν ξ origin d)) (ho : μ.Occurs X.coaction)
    (hZ : FiniteTypeMultiplicities Z.coaction) (hcoord : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (S : PositiveStrings C.fit (B₁) C.degree (T₁) (G.flag a).parabolicData.compact.coordinate
      Z.coaction W) :
    D.IsLowest (G.member Z ν ξ origin a).coaction μ := by
  refine ⟨G.occurs Z ν ξ K d a origin origin X hi ho,_,hμ,fun σ ψ hocc hψ ↦ ?_⟩
  let _ := compactRestriction (G.flag a).parabolicData.compact.coordinate σ
  let _ := Z.coaction
  obtain ⟨f,hf⟩ := compact_occurring_plane_type (G.flag a) Z (G.character ν ξ a origin)
    ((G.split a).compact_trivial _) (G.determines Z ν ξ hZ a origin) hocc
  obtain ⟨p,q,hpq⟩ := plane_rows_of_type D₀ e T hcoord (S.genuine D₀ f hf hz) hψ
  obtain ⟨u,hu,hu'⟩ := hcoord.norm
  obtain ⟨n,hn⟩ := S.nonzero f hf
  have hb := C.initial_rows (B₁)
  rw [planeRows_signed, signedAxes_dual] at hb
  refine PlaneRows.minimum e.dualBasis C.fit hb hpq hcoord.shift hu hu' (fun i ↦ ?_) ?_
  · have h := (C.degrees i).2
    change tailWeight α C.size i + 1 ≤ 2 * (zeroLength β - rank α β) + 3 at h
    omega
  apply plane_prefix_signed D₀ C.fit e o hcoord hψ hpq _ hn
    (fun i ↦ (C.degree i : ℤ) + 2*n i) (fun i ↦ ?_) (S.rotated f n)
  change (tailWeight α C.size i : ℤ) + 1 ≤ ((tailWeight α C.size i + 1 : ℕ) : ℤ) + _
  omega

#print axioms oriented_lowest
end PlaneFlags
end ClassicalFPP.SectionSeven
