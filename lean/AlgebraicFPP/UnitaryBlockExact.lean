import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.InductionStageExact
import AlgebraicFPP.SubquotientTransport

/-! Filtrations of the inducing representation in the unitary block series. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


/-- Any selected module is a subquotient for the fixed choice of
the normalized coefficient and of the coinduction and derived functors. -/
theorem selected_subquotient {X : Representations.{0} P} (h : Q.Selects X) :
    ∃ Z, Q.IsPrincipalSeries Z ∧ Representations.IsSubquotient X (Q.induceBlock Z) := by
  obtain ⟨Z,Y,N,i,q,hZ,hY,hi,hq,h₁,h₂⟩ := h
  obtain ⟨e⟩ := Q.induceBlock_iso hY
  have hs : Representations.IsSubquotient X Y :=
    ⟨N,ofMap i hi,ofMap q hq,h₁,h₂⟩
  exact ⟨Z,hZ,hs.of_isos (Iso.refl X) e⟩

/-- A simple constituent of the induced series comes from one of
the two terms of any filtration of the inducing representation. -/
theorem block_subquotient_of_exact (S : ShortComplex (Representations.{0} Q.leviPair))
    (hS : S.ShortExact) {X : Representations.{0} P} (hX : X.IsIrreducible)
    (hs : Representations.IsSubquotient X (Q.induceBlock S.X₂)) :
    Representations.IsSubquotient X (Q.induceBlock S.X₁) ∨
      Representations.IsSubquotient X (Q.induceBlock S.X₃) := by
  letI : Q.inflateBlock.PreservesZeroMorphisms := ⟨fun _ _ ↦ Representations.hom_ext rfl⟩
  let S' := S.map Q.inflateBlock
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (shortComplex_exact_iff_range S').mpr ((shortComplex_exact_iff_range S).mp hS.exact)
    · letI : Mono S.f := hS.mono_f
      exact mono_of_injective S'.f (injective_of_mono S.f)
    · letI : Epi S.g := hS.epi_g
      exact epi_of_surjective S'.g (surjective_of_epi S.g)
  exact Q.stage.subquotient_of_shortExact S' hS' d.inductionDegree hX hs

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
