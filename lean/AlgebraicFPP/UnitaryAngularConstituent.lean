import AlgebraicFPP.UnitaryPrincipalCompact
import AlgebraicFPP.UnitaryPrincipalAngular
import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.UnitarySubquotientCharacter
import AlgebraicFPP.UnitaryAngularMap
import AlgebraicFPP.ScalarEvaluationConstituent

/-! The distinguished simple constituent of the normalized unitary block principal series. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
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

/-- The principal series contains exactly one line of the prescribed
angular character. A simple Harish-Chandra subquotient retains this
character and all labelled infinitesimal characters. -/
theorem principal_angular_constituent (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    (∃ v : Z.V, v ≠ 0 ∧ ∀ w : Z.V,
      (∀ (X : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin q) (Fin q) ℂ),
        C.lie X.val = unitaryBlockDiagonal a b →
        Z.action X w = d.angularTrace 0 (C.lie X.val) • w) ↔ ∃ z : ℂ, w = z • v) ∧
    ∃ J : HC.{0} Q.leviPairPresentation.pair, Simple J ∧ J.obj.IsSubquotient Z ∧
      ∀ u : ℝ, Q.HasAngularLine u (Q.translated u J.obj) ∧
        Q.HasBlockCharacter u (Q.translated u J.obj) := by
  obtain ⟨ha,f,hs⟩ := Q.principal_compact_evaluation Z hZ
  obtain ⟨c,hc⟩ := Q.angular_character hd
  obtain ⟨v,hv,he⟩ := Q.principal_angular_line hd Z hZ
  have ht (w : Z.V) (hw : ∀ (X : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ)
      (b : Matrix (Fin q) (Fin q) ℂ), C.lie X.val = unitaryBlockDiagonal a b →
      Z.action X w = d.angularTrace 0 (C.lie X.val) • w) (T) :
      Z.action (Q.leviPair.inclusion T) w = tangentFunctional B T (c:B) • w := by
    obtain ⟨a,b,h⟩ := (UnitarySection.compact_iff _).mp
      ((Q.compact_levi (Q.leviPair.inclusion T)).mp ⟨T,rfl⟩)
    rw [hc,hw _ a b h]
  obtain ⟨hl,J,hJ,hq,w,hw,hχ⟩ :=
    simple_of_scalar_evaluation (Z := Z) Q.connected ha f hs c v hv (ht v he)
  refine ⟨⟨v,hv,fun y ↦ ⟨fun hy ↦ hl y (ht y hy),?_⟩⟩,J,hJ,hq,fun u ↦
    ⟨?_,Q.principal_subquotient_character u Z J.obj hZ hq⟩⟩
  · rintro ⟨z,rfl⟩ X a b h
    rw [map_smul,he X a b h,smul_comm]
  refine ⟨w,hw,fun X a b h ↦ ?_⟩
  obtain ⟨T,rfl⟩ := (Q.compact_levi X).mpr ((UnitarySection.compact_iff _).mpr ⟨a,b,h⟩)
  rw [Q.translated_apply]
  change J.obj.lieAction _ w + _ = _
  rw [hχ,hc,d.angularTrace_translate u,neg_mul,← add_smul,sub_eq_add_neg]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
