import AlgebraicFPP.OrdinaryUnitarySummand
import AlgebraicFPP.UnitarySummandInputs

/-! Selection of the lowest compact type in the ordinary unitary induction. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour Representations

attribute [local instance 100] LieRing.ofAssociativeRing
variable {h : Type} [LieRing h] [LieAlgebra ℂ h] {p q : ℕ}
variable {D g : Type} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [P.Presentation]

/-- A simple subquotient of the specified ordinary unitary induction
with the prescribed lowest compact weight occurs, after the scalar
translation, in the restriction to the indicated Lie algebra. -/
def InducedUnitarySummand (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (j : h → g)
    (Z : Representations.{0} P) (u : ℝ) (d : UnitaryBlockDatum p q) : Prop :=
  ∃ (A l : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing l)
    (_ : LieAlgebra ℂ l) (M : GKCoordinates (ℂ ⊗[ℝ] A) l) (_ : M.Presentation)
    (F : UnitarySignatureContext M p q) (C : UnitaryMatrixCoordinates F)
    (X : Representations.{0} M),
    C.IsStandard ∧ C.SummandRules ∧ X.IsIrreducible ∧ C.InInducedSeries d X ∧
    F.IsLowestOnModule X d.lowestWeight ∧
    ∃ T : X.V →ₗ[ℂ] Z.V, T ≠ 0 ∧
      ∀ x v, T (X.action (C.lie.symm (f x)) v) +
        (-(u : ℂ) * (f x).trace) • T v = Z.action (j x) (T v)

variable {f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q} {j : h → g} {Z : Representations.{0} P}
    {u : ℝ} {d : UnitaryBlockDatum p q}

theorem InducedUnitarySummand.ordinary (H : InducedUnitarySummand f j Z u d)
    (hd : d.IsValid) : OrdinaryUnitarySummand f j Z u d hd := by
  obtain ⟨A,l,i,k,m,n,M,R,F,C,X,std,cls,hi,hs,hl,T,hT,ht⟩ := H
  obtain ⟨e⟩ := cls.selected d hd X hi hs hl
  refine ⟨A,l,i,k,m,n,M,R,F,C,std,cls.signs,cls.lowest_once d hd,
    T.comp (linearMap e.hom),?_,?_⟩
  · intro he
    apply hT
    ext v
    obtain ⟨w,rfl⟩ := surjective_of_epi e.hom v
    exact LinearMap.congr_fun he w
  intro x v
  simp only [LinearMap.comp_apply]
  exact (congrArg (fun w ↦ T w + (-(u : ℂ) * (f x).trace) • T (linearMap e.hom v))
    ((morphism_intertwines e.hom).1 (C.lie.symm (f x)) v)).trans (ht x (linearMap e.hom v))

end ClassicalFPP
