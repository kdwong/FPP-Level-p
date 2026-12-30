import AlgebraicFPP.UnitaryBorelSpan
import AlgebraicFPP.UnitaryAngularAgreement
import AlgebraicFPP.UnitaryAngularCharacter
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.UnitarySplitConnected
import AlgebraicFPP.CompactCharacterOccurrence
import AlgebraicFPP.Symplectic.NormalizedCoefficient

/-! Occurrence of the angular character in the algebraic unitary principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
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

/-- The normalized coefficient and the prescribed compact weight agree
on the full intersection of the two Lie algebras. -/
theorem inducing_on_compact (hd : d.IsValid) {W : Representations.{0} Q.borelPair}
    (hW : Q.HasInducingCharacter W) (X : Q.borel) (T : AlgebraicGroupLieAlgebra ℂ B)
    (h : LieSubalgebra.inclusion Q.borel_le X = Q.leviPair.inclusion T) (w : W.V) :
    W.action X w = d.angularTrace 0 (C.lie (Q.leviPair.inclusion T).val) • w := by
  obtain ⟨ht,hr⟩ := Q.compact_borel_entries X T h
  rw [hW.2.1,← h]
  have hχ := (Q.angular_split_trace hd (C.lie X.val) _ ht).trans
    (Q.inducing_even_part _ hr).symm
  exact congrArg (fun a : ℂ ↦ a • w) hχ.symm

/-- The angular line occurs in every realization of the normalized
principal series, including at repeated and zero exponents. -/
theorem principal_angular_line (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    Q.HasAngularLine 0 Z.action := by
  obtain ⟨W,Y,e,hW,hM,he⟩ := hZ
  obtain ⟨c,hc⟩ := Q.angular_character hd
  obtain ⟨a⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hW.1
  have hj : Function.Injective (LieSubalgebra.inclusion Q.borel_le) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Q.levi ↦ z.val) h)
  obtain ⟨v,hv,ht⟩ := compact_character_occurs Q.splitCompactRestriction Q.split_connected
    (LieSubalgebra.inclusion Q.borel_le) hj Q.borel_inclusion.1 Q.borel_compact_span hM
    (e := e) (Z := Z) he c (a 1) (by simp) (by
      intro X T h w
      rw [hc]
      exact Q.inducing_on_compact hd hW X T h w)
  refine ⟨v,hv,fun X U V h ↦ ?_⟩
  obtain ⟨T,hT⟩ := (Q.compact_levi X).mpr
    ((UnitarySection.compact_iff _).mpr ⟨U,V,h⟩)
  rw [← hT,ht,hc]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
