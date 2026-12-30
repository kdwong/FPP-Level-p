import AlgebraicFPP.UnitaryBlockExact
import AlgebraicFPP.UnitaryBlockOccurrence
import AlgebraicFPP.UnitaryHeightSubquotient
import AlgebraicFPP.CyclicFiltration
import AlgebraicFPP.UnitaryAngularFunctional
import AlgebraicFPP.UnitaryOrientationInduction
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! Simultaneous angular lifts from a simple constituent. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


/-- A simple subquotient containing two oriented lowest compact
types forces both angular lines into a single cyclic module of the
inducing principal series. -/
theorem two_angular_lifts (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (s t : Fin d.length → Bool)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} P} (hX : X.IsIrreducible)
    (hs : Representations.IsSubquotient X (Q.induceBlock Z))
    (h₁ : F.IsLowestOnModule X (d.orient s).lowestWeight)
    (h₂ : F.IsLowestOnModule X (d.orient t).lowestWeight) :
    ∃ v w : Z.V, v ≠ 0 ∧ Q.AngularVector s Z.action v ∧
      w ≠ 0 ∧ Q.AngularVector t Z.action w ∧ Z.InCyclic v w := by
  let R₀ := Q.leviPairPresentation
  letI := R₀.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap R₀.injective
  let χ (b : Fin d.length → Bool) (x : Q.levi) :=
    (d.orient b).angularTrace 0 (C.lie x.val)
  have hz (b : Fin d.length → Bool) : (Q.withOrientations b).HasHeightScalar Z :=
    (Q.withOrientations b).principal_height (d.orient_valid hd b) Z
      (Q.principal_withOrientations b Z hZ)
  obtain ⟨_,ho,_⟩ := h₁
  obtain ⟨_,ho',_⟩ := h₂
  obtain ⟨v,hv,h⟩ := (Q.withOrientations s).block_occurrence_angular hc
    (d.orient_valid hd s) (hz s) hs ho
  have hu (w : Z.V) (hw : Z.CompactEigen (χ s) w) : ∃ a : ℂ, w = a • v :=
    Q.angular_proportional (d.orient_valid hd s) hZ hv h hw
  obtain ⟨U,W,i,q,e,hE,hi,hq,hc₀,hv₀⟩ := cyclic_filtration (Z := Z)
    Q.connected R₀.linearReductivity (χ s) v hu
  rcases Q.block_subquotient_of_exact (CategoryTheory.ShortComplex.mk i q e) hE hX hs with hU|hW
  · obtain ⟨w,hw,hw'⟩ := (Q.withOrientations t).block_occurrence_angular hc
      (d.orient_valid hd t) ((hz t).submodule i hi) hU ho'
    have hn : linearMap i w ≠ 0 := fun e' ↦ hw (hi (e'.trans (map_zero _).symm))
    exact ⟨v,linearMap i w,hv,h,hn,hw'.map i,hc₀ w⟩
  obtain ⟨w,hw,hw'⟩ := (Q.withOrientations s).block_occurrence_angular hc
    (d.orient_valid hd s) ((hz s).quotient q hq) hW ho
  exact (hw (hv₀ w hw')).elim

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
