import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallExchange
import AlgebraicFPP.PlaneWallEnd
import AlgebraicFPP.PlaneRestrictedTrial

/-! Detection of the ambient trial type by a comparison induced at an end. -/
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

open PlaneEnd
include W hθ hc S hχ hir hS hZ in
theorem end_in_stages
    (U : RelativeSide F (Pi.single i 1) (y:ℂ) Z pt.preservesBracket ν χ)
    {J₁ : Representations.{0} (M (F.H z))}
    (f : (U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z ⟶ J₁)
    {Y₀ Y₁ : Representations.{0} P.pairCoordinates} (g₀ : Y₀ ⟶ Y₁)
    (hg : InStages O P.preservesBracket χ g₀ f)
    (hs : Point a b (.inr i) (.inl i) z)
    (hrank : Fintype.card J + 1 = 4*r + 2*m) (hodd : Fintype.card D.I + 1 = 2*r + 2*m)
    (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*m+1)
    (hy : (l i:ℝ)/2 < y)
    (hmin : ∀ (X : AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z)))
      (Y : D.I → D.I → AlgebraicGroupLieAlgebra ℂ (B₁ (F.H z))),
      ((M (F.H z)).inclusion X).val = (D.E i).val →
      (∀ s ∈ endAxes D.e i, ∀ t ∈ endAxes D.e i, s ≠ t →
        ((M (F.H z)).inclusion (Y s t)).val = (D.K s t).val) →
      PlaneEnd.LowestAction (U.inner.parabolicData.compact.tangent ∘ T) f
        ((M (F.H z)).inclusion X) (fun s t ↦ (M (F.H z)).inclusion (Y s t))
          D.Φ (endAxes D.e i) θ m i) :
    Detects τ g₀ := by
  obtain ⟨X,Y,hX,hY⟩ := W.end_rotations D.e D.odd D.axes D.disjoint D.E D.K D.hE D.hK
    ((hs.end_level.1 i).mpr rfl)
  refine InStages.detects O P.preservesBracket χ g₀ f hg S.meets hχ τ ?_
  exact RelativeSide.at_end W hθ T hc D.row D.e D.f D.odd X Y (restricted τ O) U f hs
    hrank hodd D.axes D.disjoint ((congrArg F.L hX).trans (D.hE i))
    (fun s hs t ht h ↦ (congrArg F.L (hY s hs t ht h)).trans (D.hK s t h))
    D.square hl hu hy D.onto (restricted_law S D U T hc)
    (restricted_row S D X Y hX hY) hS hZ hir (restricted_weights S D U T hc)
    (hmin X Y hX hY)

#print axioms end_in_stages
end Trial
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
