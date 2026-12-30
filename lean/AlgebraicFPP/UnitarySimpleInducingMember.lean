import AlgebraicFPP.UnitaryBlockExact
import AlgebraicFPP.UnitaryBlockOccurrence
import AlgebraicFPP.UnitaryHeightSubquotient
import AlgebraicFPP.UniqueLineFiltration
import AlgebraicFPP.UnitarySimpleAngularIso
import AlgebraicFPP.UnitaryPrincipalEigenMultiplicity

/-! Passage from the full principal series to the simple angular constituent. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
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


/-- If a simple subquotient contains the indicated compact type,
one may replace the full Levi principal series by its simple angular
constituent without losing that subquotient. -/
theorem replace_by_angular (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} P} (hx : X.IsIrreducible)
    (hs : Representations.IsSubquotient X (Q.induceBlock Z))
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction)
    {J : Representations.{0} Q.leviPair} (hj : Representations.IsSubquotient J Z)
    (ha : Q.HasAngularLine 0 J.action) :
    Representations.IsSubquotient X (Q.induceBlock J) := by
  let χ (x : Q.levi) := d.angularTrace 0 (C.lie x.val)
  let p₀ (W : Representations.{0} Q.leviPair) :=
    Q.HasHeightScalar W ∧ Representations.IsSubquotient X (Q.induceBlock W)
  have hp (W) (h : p₀ W) : ∃ w : W.V, w ≠ 0 ∧ W.CompactEigen χ w :=
    Q.block_occurrence_angular hc hd h.1 h.2 ho
  obtain ⟨v,hv,hv'⟩ := ha
  have he : J.CompactEigen χ v := by
    intro x ht
    obtain ⟨a,b,h⟩ := (UnitarySection.compact_iff _).mp ((Q.compact_levi x).mp ht)
    exact hv' x a b h
  have h : p₀ J := by
    refine transfer_to_unique_line Q.leviPairPresentation.linearReductivity χ p₀
      ?_ hp ⟨Q.principal_height hd Z hZ,hs⟩ ?_ hj hv he
    · intro U Y W i q e hE hi hq hY
      rcases Q.block_subquotient_of_exact (ShortComplex.mk i q e) hE hx hY.2 with h|h
      · exact .inl ⟨hY.1.submodule i hi,h⟩
      exact .inr ⟨hY.1.quotient q hq,h⟩
    exact Q.principal_eigen_proportional hd hZ
  exact h.2

/-- The inducing representation may be chosen simple, with both
the prescribed infinitesimal characters and the angular line. -/
theorem simple_inducing_member (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {X : Representations.{0} P} (hx : X.IsIrreducible) (hX : Q.Selects X)
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction) :
    ∃ J : Representations.{0} Q.leviPair, J.IsIrreducible ∧
      Q.HasAngularLine 0 J.action ∧ Q.HasBlockCharacter 0 J.action ∧
      Representations.IsSubquotient X (Q.induceBlock J) ∧
      ∃ Z, Q.IsPrincipalSeries Z ∧ Representations.IsSubquotient J Z := by
  obtain ⟨Z,hZ,hs⟩ := Q.selected_subquotient hX
  obtain ⟨_,J,hJ,hq,ha⟩ := Q.principal_angular_constituent hd Z hZ
  have h := ha 0
  rw [Q.translated_zero] at h
  have hj : Representations.IsSubquotient (P := Q.leviPair) J.obj Z := by
    obtain ⟨S,i,q,hi,hq'⟩ := hq
    exact ⟨S,i,q,GK.injective i,GK.surjective q⟩
  exact ⟨J.obj,(ABPTV.inCoordinates_simple Q.leviPairPresentation J).mp hJ,h.1,h.2,
    Q.replace_by_angular hc hd hZ hx hs ho hj h.1,Z,hZ,hj⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
