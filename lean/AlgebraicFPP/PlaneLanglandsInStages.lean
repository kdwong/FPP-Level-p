import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardInStages
import AlgebraicFPP.PlaneStandardImage
import AlgebraicFPP.PlaneLastLengths

/-! The Langlands image on the relative Levi and the restriction in stages. -/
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

open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
open PlaneEnd SpinClifford Axes

local notation "Src" => (N.parameterFunctor ν P.preservesBracket).obj Z
local notation "Tgt" => (N'.parameterFunctor ν' P.preservesBracket).obj Z

/-- At a positive parameter the irreducible image contains the
specified lowest compact types, which have multiplicity one in the
standard module. At parameter zero only invertibility is required. -/
def ViaLowestTypes {t : ℝ}
    (U : RelativeSide F d (t:ℂ) Z pt.preservesBracket ν χ)
    (U' : RelativeSide F (-d) (-(t:ℂ)) Z pt.preservesBracket ν' χ)
    (g₀ : Src ⟶ Tgt)
    (lowest : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      TauCeti.Comodule ℂ (B₁ (F.H z)) V → Prop) : Prop :=
  ∃ f : ((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z) ⟶
    ((U'.inner.parameterFunctor U'.parameter pt.preservesBracket).obj Z),
      InStages O P.preservesBracket χ g₀ f ∧ StandardImage f t @lowest

theorem ViaLowestTypes.standard {t : ℝ}
    {U : RelativeSide F d (t:ℂ) Z pt.preservesBracket ν χ}
    {U' : RelativeSide F (-d) (-(t:ℂ)) Z pt.preservesBracket ν' χ}
    {g₀ : Src ⟶ Tgt}
    {lowest : ∀ {V : Type} [AddCommGroup V] [Module ℂ V],
      TauCeti.Comodule ℂ (B₁ (F.H z)) V → Prop}
    (h : ViaLowestTypes U U' g₀ @lowest)
    {S : ((U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z).V → Prop}
    (hs : ∀ Y : Representations.{0} (M (F.H z)),
      let J₀ := (U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z
      PreservesTypes J₀ Y @lowest → PlaneProjection.Retains J₀.V Y.V J₀.coaction Y.coaction S) :
    StandardInStages U U' g₀ S := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,h.standard hs⟩

#print axioms ViaLowestTypes.standard
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
