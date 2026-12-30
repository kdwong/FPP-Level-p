import AlgebraicFPP.UnitaryInitialScalar
import AlgebraicFPP.UnitaryIntervalProjection
import AlgebraicFPP.UnitaryPositiveCompactCopy
import AlgebraicFPP.UnitaryWeightedReturn
import AlgebraicFPP.UnitaryPacketMultiplicity

/-! Negativity on the selected constituent for an interval of arbitrary length. -/
noncomputable section
open TauCeti.Comodule CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 5210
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
variable [FiniteDimensional ℂ g]
open UnitaryPieri RationalCoinduction
local notation "Res" => P.compactRestrictionFunctor
open Polynomial
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))
local notation "Kᶜ" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
variable (Z : Representations.{0} Q.leviPair)
open UnitaryRows
variable {r : Bool} {ν : UnitaryWeight p q}

/-- Strict negativity in the neighboring isotypic component. The
lowest compact type in the full induction has multiplicity one. No
irreducibility of that induction is required. -/
theorem interval_negative (std : C.HasStandardCompactTypes) (hd : d.IsValid)
    (hp : 0 < p) (hq : 0 < q)
    (hν : ν.IsDominantIntegral) (i j : I)
    (hi : raisedRow p q r i = true) (hj : raisedRow p q r j = false)
    (hw : RowExtremal (topBracket p q) d.lowestWeight.top ν.top (single i j 1))
    (hw' : RowExtremal (bottomBracket p q) d.lowestWeight.bottom ν.bottom (single i j 1))
    {a z : Fin d.length} (ha : d.coordinateBlock j = a) (hz : d.coordinateBlock i = z)
    (haz : a ≤ z) (flat : d.Flat a z r) (hsize : 0 < blockRowSize r (d.block a))
    (hgap : d.IntervalParameter a z r)
    (hZ : Q.IsPrincipalSeries Z)
    (hX : Representations.IsSubquotient (F.representation d) (Q.induceBlock Z))
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hpos : F.PositiveOn d H d.lowestWeight) :
    F.NegativeOn d H ν := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  let σ := F.compactType ν hν
  obtain ⟨_,ho,hp'⟩ := hpos
  obtain ⟨f,hf,G,hg,hG⟩ := C.positive_compact_copy (τ := τ) H ho hp'
  have hsub : Langlands.HarishChandra.GK.IsSubquotient (F.representation d)
      (Q.induceBlock Z) := by
    obtain ⟨N,i,q,hi,hq⟩ := hX
    exact ⟨N,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  have h₀ : Representations.IsSubquotient Z Z :=
    ⟨Z,𝟙 Z,𝟙 Z,fun _ _ e ↦ e,fun y ↦ ⟨y,rfl⟩⟩
  have hm : τ.OccursOnce (Q.induceBlock Z).coaction :=
    Q.induced_lowest_once std hd hZ h₀
      (ABPTV.occurs_of_gk_subquotient R R.linearReductivity hsub τ ho)
  obtain ⟨f',hf',hc⟩ := Q.stage.common_scalar hm hX f hf
  obtain ⟨T,hT,x,hx,φ,hφ,v,he,hneg⟩ := Q.initial_scalar Z std hd hZ haz hgap f' hf'
  obtain ⟨b,hb,hs,G',hc',w,h₁,h₂,h₃,hproj⟩ := interval_projection std hd hp hq
    hν i j hi hj hw hw' ha hz haz flat hsize T hT x hx φ hφ G hg
  obtain ⟨P',hP⟩ := hneg w h₁ h₂ h₃
  letI : Nontrivial (Vᶜ τ) := ⟨x,0,hx.ne⟩
  obtain ⟨t,y,hy⟩ := negative_of_weighted_return (S := Q.stage)
    (Y := Q.stage.coinduction.obj (Q.inflateBlock.obj Z)) (n := d.inductionDegree)
    H f f' hc G G' hG hb hc' hs hproj hφ.1 v he P' hP
  exact ⟨hν,linearMap t y,tangent_isotypic t y,hy⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
