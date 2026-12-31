import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularIntegrals
import AlgebraicFPP.PlanePositiveWall
import AlgebraicFPP.PlaneMotionComparisons

/-! Adjacent chambers on the full space of inducing parameters. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace SplitMatrices
variable {F : SplitMatrices P r J}
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

local notation "u" => rationalStabilizerRestriction P.adjoint
local notation "M" => splitLevi P
local notation "G₀" Y:arg => SRV.elementCentralizer Y
local notation "L₁" Y:arg => F.L.comp (G₀ Y).incl
local notation "B₁" Y:arg => rationalStabilizerCoordinate P.adjoint Y
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair} {ν' : PairCharacter N'.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))
  (hc : ∀ n, F.L ((splitLevi P (F.H c.val)).inclusion (T n)).val = θ • R.circle n)


open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
open SectionFour SectionFive Langlands.HarishChandra
variable {l : Fin r → ℕ} {j : Fin r} {x : Fin r → ℝ} {h : ℝ} {m : ℕ}
    {τ : CompactType A} (D : Trial F R τ.action l j θ)
    (hir : Z.IsIrreducible)
    (hS : Strings l (fun n ↦ Z.action ((splitLevi P (F.H c.val)).inclusion (T n))))
    (hZ : ∀ (Y : SRV.elementCentralizer (F.H c.val)) (v : Fin r → ℝ), Y.val = F.H v → Z.action Y = 0)
    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)
    (G₁ : PlaneFlags P (splitLevi P (F.H c.val)) (Fin r → ℂ) r)


local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "u₁" => parameter 2 x
local notation "u₂" => parameter 2 (slope (I₀))
local notation "mod₀" => G₁.member Z u₁ u₂
local notation "char₀" => G₁.character u₁ u₂
local notation "ev₀" => G₁.eval Z u₁ u₂


variable {G₁} (L : F.ClosedIntegrals (G₁.seriesEvaluation Z))

/-- Restriction in stages and the relative standard image theorem at
a single real character. This statement is independent of the choice
of moving and stationary coordinates. -/
def ClosedIntegrals.adjacent : Prop :=
  ∀ (y : Fin r → ℝ) a b, SignedOrder.Adjacent a b →
    ∀ h : F.ClosedCone (parameter 2 y) a b,
    RankOneImages F c R θ T a b n y Z
      ((G₁.split a).character (parameter 2 y)) ((G₁.split b).character (parameter 2 y))
      (L.op (parameter 2 y) a b h)

theorem ClosedIntegrals.at_parameter (hL : L.adjacent (R := R) (θ := θ) (n := n) T)
    (y : Fin r → ℝ) (a b : Grade r) (hab : SignedOrder.Adjacent a b)
    (η : Dual ℂ (Fin r → ℂ)) (he : η = parameter 2 y)
    (h : F.ClosedCone η a b) :
    TwoRelativeIntegrals F c R θ T a b n y Z
      ((G₁.split a).character η) ((G₁.split b).character η)
      (L.op η a b h) := by
  subst η
  exact (hL y a b hab h).relative T

theorem ClosedIntegrals.walls (hL : L.adjacent (R := R) (θ := θ) (n := n) T) :
    RestrictionAtWalls (R := R) (θ := θ) (n := n) (l := l)
      (x := x) (h := h) (Z := Z) T G₁ (G₁.onLine Z u₁ u₂ L.family) := by
  intro t a b hab _ hreg
  exact L.at_parameter T hL ((par) t) a b hab _
    (parameter_motion 2 x (I₀) t) hreg

#print axioms ClosedIntegrals.walls
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
