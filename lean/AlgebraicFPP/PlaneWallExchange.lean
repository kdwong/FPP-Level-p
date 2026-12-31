import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallCoordinates
import AlgebraicFPP.PlaneOperatorInStages
import AlgebraicFPP.PlaneLeadingExchange

/-! Exchange of two planes over the common wall, with either assignment of the signs. -/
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
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))
  (hc : ∀ n, F.L ((splitLevi P (F.H c.val)).inclusion (T n)).val = θ • R.circle n)

namespace RelativeSide
open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
variable {l : Fin r → ℕ} {j i k : Fin r} {x : Fin r → ℝ} {h y t : ℝ} {m : ℕ}

include W hθ hc in
theorem exchange (U : RelativeSide F (normal p q) (y:ℂ) Z pt.preservesBracket ν χ)
    {J₁ : Representations.{0} (M (F.H z))}
    (f : (U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z ⟶ J₁)
    (hs : Point a b p q z) (hd : i ≠ k)
    (he : ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i)
    (pl : Planes m l x h) (D : FirstDegree l x h j) (ht : 0 ≤ t)
    (hl : l k ≤ l i) (hy : 0 ≤ y) (hw : PlaneExchange.Crossing l x h t i k y)
    (hθ' : θ*θ = -1) (hir : Z.IsIrreducible)
    (hS : Strings l (fun n ↦ Z.action ((M (F.H c.val)).inclusion (T n))))
    (hZ : ∀ (Y : G₀ (F.H c.val)) (v : Fin r → ℝ), Y.val = F.H v → Z.action Y = 0)
    (h₀ : y = 0 → Function.Injective (linearMap f))
    (hmin : 0 < y → PlaneExchange.LowestAction
      (U.inner.parabolicData.compact.tangent ∘ T) f U.H.val i k (supported (L₁ (F.H z)) R (others i k)))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : TauCeti.Comodule ℂ (rationalStabilizerCoordinate P.adjoint (F.H z)) Y)
    (hsup : WeightSpan l j (fun n ↦ rowAction τ (tangentFunctional _
      (U.inner.parabolicData.compact.tangent (T n))))) :
    Detects τ f := by
  obtain ⟨S⟩ := W.signed
  obtain ⟨s,hsg,hm⟩ := W.normal_matrix hd he
  obtain ⟨C,E⟩ := rotations W hθ T hc U
  refine PlaneExchange.exchange_at_wall U.inner pt.preservesBracket U.parameter Z T U.H f
    pl D ht hd hl hy hw hS U.positive U.flag (hZ _ _ U.retract) U.height U.trivial hir
    S hθ' C E U.lifts (isolated_regular c) (hs.other_planes he) (sign_square p q)
    (hs.pair hd he) hsg (U.matrix.trans hm) (fun X ↦ (W.compact_range z X).mpr)
    h₀ ?_ τ U.meets hsup
  intro e B hX hU hz hp
  exact PlaneExchange.minimum_action U.inner pt.preservesBracket U.parameter Z T U.H f
    U.meets U.trivial hS (hmin hp) e B hX hU hz

#print axioms exchange
end RelativeSide
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
