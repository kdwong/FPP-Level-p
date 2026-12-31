import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardInStages
import AlgebraicFPP.PlaneWallHeights

/-! Comparison on the ambient compact type for the last orthogonal interval. -/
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
    (hir : Z.IsIrreducible)
    (hS : Strings l (fun n ↦ Z.action ((splitLevi P (F.H c.val)).inclusion (T n))))
    (hZ : ∀ (Y : SRV.elementCentralizer (F.H c.val)) (v : Fin r → ℝ), Y.val = F.H v → Z.action Y = 0)

    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)
    (L : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H a.val) N)
    (L' : IsFlag P (rationalStabilizerRestriction P.adjoint (F.H c.val)) (F.H b.val) N')
    {v : Fin r → ℝ}
    (hν : ν.value.val = 1) (hν' : ν'.value.val = 1)
    (hv : ∀ X, ν.differential X = (2*n⁻¹) * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H v) X.val)
    (hv' : ∀ X, ν'.differential X = (2*n⁻¹) * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H v) X.val)
    {g₀ : (N.parameterFunctor ν P.preservesBracket).obj Z ⟶
      (N'.parameterFunctor ν' P.preservesBracket).obj Z}
    (H : TwoRelativeIntegrals F c R θ T a b n v Z ν ν' g₀)

include K hr W hθ hc D hir hS hZ hs ho hn L L' hν hν' hv hv' H

theorem integral_end (had : SignedOrder.Adjacent a b)
    (hcr : Crosses a b (.inr i) (.inl i))
    (hrank : Fintype.card J + 1 = 4*r + 2*(m+1)) (hodd : Fintype.card D.I + 1 = 2*r + 2*(m+1))
    (pl : Planes m l x h) (hy : (l i:ℝ)/2 < v i) : Detects τ g₀ := by
  have ht : 0 < v i := lt_of_le_of_lt (by positivity) hy
  obtain ⟨z,hp⟩ := Wall.meet had hcr
  letI := splitLeviPresentation P (F.H z) K hr (F.real z)
  obtain ⟨O,S,χ,hχ,heχ,U,U',hU⟩ :=
    F.opposite_wall K hr L L' Z ν ν' hp (at_unit i) (2*n⁻¹) (v i) v (at_short i v)
      hν hν' hv hv' (F.end_height hs ho hn v i)
  obtain ⟨f,hf,hpos⟩ := H.last i ht z hp O S χ hχ heχ U U' hU
  refine end_in_stages W hθ T hc D S hχ hir hS hZ U f g₀ hf hp hrank hodd
    (fun k ↦ (pl.degrees k).1) (by have hu := (pl.degrees i).2; omega) hy ?_
  intro X₁ Y₁ hX hY
  exact end_minimum _ D.e D.odd D.Φ X₁ Y₁ hrank hodd D.axes D.disjoint
    ((congrArg F.L hX).trans (D.hE i))
    (fun s hs t ht h ↦ (congrArg F.L (hY s hs t ht h)).trans (D.hK s t h))
    (hpos.positive ht)

#print axioms integral_end
end Trial
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
