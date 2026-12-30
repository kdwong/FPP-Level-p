import AlgebraicFPP.UnitaryBlockExact
import AlgebraicFPP.UnitaryInducedUnique
import AlgebraicFPP.CompactSubquotientMultiplicity
import AlgebraicFPP.UnitaryOrientationInduction

/-! Compact multiplicity one from the actual unitary induced series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- The prescribed type in every irreducible realization has
multiplicity one, directly from the inducing character. -/
theorem InInducedSeries.occurs_once (h : C.InInducedSeries d X) (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce X.coaction := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨Z,hZ,hX⟩ := Q.selected_subquotient hQ
  have hsub : Langlands.HarishChandra.GK.IsSubquotient X (Q.induceBlock Z) := by
    obtain ⟨N,i,q,hi,hq⟩ := hX
    exact ⟨N,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  have h₀ : Representations.IsSubquotient Z Z :=
    ⟨Z,𝟙 Z,𝟙 Z,fun _ _ e ↦ e,fun y ↦ ⟨y,rfl⟩⟩
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  have hm := Q.induced_lowest_once hc hd hZ h₀
    (ABPTV.occurs_of_gk_subquotient R R.linearReductivity hsub τ ho)
  exact hm.of_subquotient R.linearReductivity hsub ho

theorem lowest_once_of_standard (std : C.IsStandard) (hd : d.IsValid) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction := by
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 _ hd).2.2
  obtain ⟨_,ho,_⟩ := (std.2.2 _ hd).1
  exact hX.occurs_once std.1 hd ho

end UnitaryMatrixCoordinates

end ClassicalFPP
