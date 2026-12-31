import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneIntegralComparisons
import AlgebraicFPP.PlaneInducingCircles

/-! Application of the standard integral on the nonnegative crossed coroot cone. -/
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

/-- The domain is the closed cone in the crossed coroots. The
conclusion uses only adjacent orders; no signs or comparison
hypotheses on ambient compact types occur here. -/
def RestrictionAtWalls (L : AlgebraicKnappSteinFamily (mod₀)) : Prop :=
  ∀ t a b (_ha : SignedOrder.Adjacent a b),
    (∀ β, F.Joint β → 0 < β a.val → β b.val < 0 → 0 ≤ corootValue 2 β (par t)) →
    ∀ hr : L.regular t a b,
      TwoRelativeIntegrals F c R θ T a b n (par t) Z ((char₀) a t) ((char₀) b t)
        (L.operator t a b hr)

include hr W hθ hc hir hS hZ hs ho hn in
theorem motion_comparisons
    (hrank : Fintype.card J + 1 = 4*r + 2*(m+1)) (hodd : Fintype.card D.I + 1 = 2*r + 2*(m+1))
    (pl : Planes m l x h) (hj : FirstDegree l x h j)
    (hG : ∀ a, IsFlag P (u (F.H c.val)) (F.H a.val) (G₁.flag a))
    (hproj : ∀ a X, (G₁.split a).projection X = (F.dualAxes c hs ho).coordinates X.val)
    (C : CompactCoordinates K.complexPoints (typeAt K.complexPoints τ) (mod₀))
    (L : AlgebraicKnappSteinFamily (mod₀))
    (root : F.OnCoroots 2 (par) L (ev₀))
    (ht : RestrictionAtWalls (R := R) (θ := θ) (n := n) (l := l) (x := x) (h := h)
      (Z := Z) T G₁ L) :
    PlaneComparisons l j (I₀) (C.operators (e := par) L (root.restrict (by norm_num)).forward) := by
  have hp : ∀ a t X, ((char₀) a t).differential X = 2 * n⁻¹ * κ (F.H (par t)) X.val := by
    intro a t X
    unfold PlaneFlags.character splitLine
    rw [(G₁.split a).differential,parameter_motion,hproj]
    exact F.parameter_apply c hs ho hn _ _ _
  apply integral_comparisons K hr W hθ T hc D hir hS hZ hs ho hn G₁ _ _ hrank hodd pl hj hG hp C L
  intro t a b hf had
  apply ht t a b had
  intro β hβ ha hb
  obtain ⟨γ,hγ,h₁,h₂,u₀,hu,he⟩ := crossed_value (k := 2) (by norm_num) hβ ha hb
  rw [he]
  exact mul_nonneg hu.le (hf.all_relative hγ h₁ h₂)

#print axioms motion_comparisons
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
