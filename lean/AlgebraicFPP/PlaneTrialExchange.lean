import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallExchange
import AlgebraicFPP.PlaneWallEnd
import AlgebraicFPP.PlaneRestrictedTrial

/-! Detection of the ambient trial type by a comparison induced at an exchange. -/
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

namespace Trial
open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
variable {l : Fin r → ℕ} {j i k : Fin r} {x : Fin r → ℝ} {h y t : ℝ} {m : ℕ}

    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y}
    (D : Trial F R τ l j θ)
    (S : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H z)) (F.H z) O)
    (hχ : χ.value.val = 1)
    (hir : Z.IsIrreducible)
    (hS : Strings l (fun n ↦ Z.action ((splitLevi P (F.H c.val)).inclusion (T n))))
    (hZ : ∀ (Y : SRV.elementCentralizer (F.H c.val)) (v : Fin r → ℝ), Y.val = F.H v → Z.action Y = 0)

include W hθ hc D S hχ hir hS hZ in
theorem exchange_in_stages
    (U : RelativeSide F (normal p q) (y:ℂ) Z pt.preservesBracket ν χ)
    {J₁ : Representations.{0} (M (F.H z))}
    (f : (U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z ⟶ J₁)
    {Y₀ Y₁ : Representations.{0} P.pairCoordinates} (g₀ : Y₀ ⟶ Y₁)
    (hg : InStages O P.preservesBracket χ g₀ f)
    (hs : Point a b p q z) (hd : i ≠ k)
    (he : ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i)
    (pl : Planes m l x h) (J : FirstDegree l x h j) (ht : 0 ≤ t)
    (hl : l k ≤ l i) (hy : 0 ≤ y) (hw : PlaneExchange.Crossing l x h t i k y)
    (h₀ : y = 0 → Function.Injective (linearMap f))
    (hmin : 0 < y → PlaneExchange.LowestAction
      (U.inner.parabolicData.compact.tangent ∘ T) f U.H.val i k (supported (L₁ (F.H z)) R (others i k))) :
    Detects τ g₀ := by
  refine InStages.detects O P.preservesBracket χ g₀ f hg S.meets hχ τ ?_
  exact RelativeSide.exchange W hθ T hc U f hs hd he pl J ht hl hy hw D.square hir hS hZ h₀ hmin
    (restricted τ O) (restricted_weights S D U T hc)

#print axioms exchange_in_stages
end Trial
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
