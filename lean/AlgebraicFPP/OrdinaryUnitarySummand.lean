import AlgebraicFPP.OrdinaryUnitaryComparison
import AlgebraicFPP.NonzeroTensorComponent
import ClassicalFPP.SectionSevenLeviCover

/-! An ordinary unitary summand of the Levi restriction determines the first tensor factor on every compatible cover. -/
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
open RationalComodule SectionFour SectionSeven CompactFactor

attribute [local instance 100] LieRing.ofAssociativeRing
variable {B h : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation] {p q : ℕ}
variable {D g : Type} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [P.Presentation]

/-- The restriction of the given Levi representation to the indicated
Lie subalgebra admits a nonzero map from the specified ordinary unitary
module with the scalar trace translation. -/
def OrdinaryUnitarySummand (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (j : h → g)
    (Z : Representations.{0} P) (u : ℝ) (d : UnitaryBlockDatum p q) (hd : d.IsValid) : Prop :=
  ∃ (A l : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing l)
    (_ : LieAlgebra ℂ l) (M : GKCoordinates (ℂ ⊗[ℝ] A) l) (_ : M.Presentation)
    (F : UnitarySignatureContext M p q) (C : UnitaryMatrixCoordinates F),
    C.IsStandard ∧ F.ChainSigns ∧
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction ∧
    ∃ T : (F.representation d).V →ₗ[ℂ] Z.V, T ≠ 0 ∧
      ∀ x v, T ((F.representation d).action (C.lie.symm (f x)) v) +
        (-(u : ℂ) * (f x).trace) • T v = Z.action (j x) (T v)

variable {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation] {Γ : PairConjugation P}
  {γ : PairConjugation Q} {δ : PairConjugation N}
  {Z : Representations.{0} P} {Y : Representations.{0} Q} {W : Representations.{0} N}
  {f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q} {j : h → g} {u : ℝ}
  {d : UnitaryBlockDatum p q} {hd : d.IsValid}

theorem OrdinaryUnitarySummand.comparison
    (hs : OrdinaryUnitarySummand f j Z u d hd)
    (L : LeviCover Γ γ δ Z Y W) (hj : ∀ x, L.map.lie (x,0) = j x) :
    OrdinaryUnitaryComparison f u d hd Y := by
  obtain ⟨A,l,i,k,m,n,M,R,F,C,std,hF,hm,T,hT,ht⟩ := hs
  refine ⟨A,l,i,k,m,n,M,R,F,C,std,hF,hm,?_⟩
  letI := productRationalTensor Y.coaction W.coaction
  letI := (L.map.pull Z).coaction
  refine nonzero_first_component (fun x ↦ (F.representation d).action (C.lie.symm (f x)))
    (fun x ↦ Y.action x) (fun x ↦ Z.action (j x)) (fun x ↦ -(u : ℂ) * (f x).trace)
    L.tensor.toLinearMap L.bijective ?_ T hT ht
  intro x v w
  rw [← hj]
  have he := L.action x 0 v w
  rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at he
  exact he

end ClassicalFPP
