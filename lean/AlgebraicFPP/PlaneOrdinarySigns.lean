import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientedLowest
import AlgebraicFPP.PlaneFlagRows

/-! Mixed signature. From the discrete inducing rows, the order of
ordinary induction and the regular operators to the signs on the
prescribed constituent. -/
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


variable [PreconnectedSpace K.K] {v : FullIndex s t 0 1 → ℝ}
    {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)}

local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)
local notation "mod₀" => G.member Z ν ξ
local notation "ev₀" => G.eval Z ν ξ
local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ

include D₀ in
theorem exceptional_family (pr : Parameters C v x)
    (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (orders : BlockOrders x (I₀) a b)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (inner : Inner P)
    (hcoord : PlaneCoordinates D e)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (hZ : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (S : PositiveStrings C.fit (B₁) C.degree (T₁) (G.flag a).parabolicData.compact.coordinate
      Z.coaction W)
    (hproj : Function.Surjective (G.flag a).parabolicData.projection)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ z, ζ (complexificationConjugation g z) = conj (ζ z))
    (hk : ∀ z : P.k, ζ z.val = 0)
    (hζ : ∀ z : (G.flag a).parabolicData.parabolic, ζ z.val = ξ ((G.split a).projection z))
    (Wt : InducingWeight (G.flag a) Z (G.split a) ν ξ)
    (R : CompactPlaneRows C.degree (I₀) j (adjointAt K.complexPoints P.pairCoordinates)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ) ζ (planeSource (G.flag a) μ) Z.coaction)
    (L : AlgebraicKnappSteinFamily (mod₀))
    {ι : Type} [DecidableEq ι] [Fintype ι] {basis : ι → Spaces (rank α β)}
    (root : OnRelativeRoots basis (par) L (ev₀))
    (wall : CompactWallRestrictions C.degree j (((G.compactPictures Z ν ξ hf).coordinates
        (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) (fun d ↦
          finite_at_compact_points K ((mod₀) origin d) (G.finite Z ν ξ hf origin d) τ)).operators
            (e := par) L root.forward))
    (N : TemperedStage (P := P) (fun u ↦ (mod₀) u a) (fun u ↦ (ev₀) u a))
    (hn : N.N.MeetsCompact)
    (hstage : ∀ u d, ∀ hd : Dominant (par u) d, Sorts x (I₀) u d a →
      ∃ O : N.OtherOrder ((mod₀) u d), ∀ (V : Representations.{0} N.M)
        (i : V ⟶ N.Z) (p : N.Z ⟶ V),
        V.IsIrreducible → i ≫ p = 𝟙 V →
        D.IsLowest (O.induction.obj V).coaction μ →
        O.Restricts i p (L.operator u d a (root.forward u d a (hd.forward a))) ∧
        O.ByGrouping i D (par u) (L.operator u d (SignedOrder.opposite d)
          (root.forward u _ _ (hd.forward _))))
    (Y : HC.{0} ρ.pair) (hy : Simple Y) (ho : μ.Occurs (obj Y).coaction)
    (hs : ∃ d, Dominant (par origin) d ∧ IsSubquotient (obj Y) ((mod₀) origin d)) :
    ∃ (J : Ray → HC.{0} ρ.pair)
      (F : PlaneFamily C x h j P K.complexPoints (fun u ↦ (mod₀) u a) (fun u ↦ obj (J u)) μ τ),
      J origin = Y ∧ SectionFive.ResidualSigns (P.pairCoordinatesConjugation F.family.real)
        (obj Y) μ τ := by
  have hu := G.families Z ν ξ K a hP h24 hproj ζ hr hk hζ hZ hf Wt R
  obtain ⟨d,hd,hY⟩ := hs
  have hl := G.oriented_lowest Z ν ξ K C D₀ e T o a d _ hY ho hf hcoord hz hμ S
  exact family_from_standard_order K (G.compactPictures Z ν ξ hf) L root pr gap hj inner
    orders (G.determines Z ν ξ hf a) (G.finite Z ν ξ hf origin) wall hl
    Y hy ho ⟨d,hd,hY⟩ hu N hn hstage

#print axioms exceptional_family
end PlaneFlags
end ClassicalFPP.SectionSeven
