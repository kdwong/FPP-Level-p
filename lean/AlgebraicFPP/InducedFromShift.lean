import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.InducedUnitarySummand
import AlgebraicFPP.UnitaryShiftTrace
import AlgebraicFPP.CoveredTensorIso
import AlgebraicFPP.CoverFirstCharacter

/-! The differential on the first tensor factor after a character
twist gives the required inclusion into the original Levi module. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover
open CategoryTheory RationalComodule SectionFour

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l] [LieAlgebra ℂ l]
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') l} [R' : P'.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P' p q}

theorem induced_summand (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (j : g₁ → g) (hj : ∀ x, M.map.lie (x,0) = j x)
    (hw : Nontrivial W.V) (N : UnitaryMatrixCoordinates F)
    (std : N.IsStandard) (cls : N.SummandRules)
    (u : ℝ) (d : UnitaryBlockDatum p q)
    (π : PairCover F.conjugation γ₁) (hπ : ∀ x, N.lie (π.lie x) = f x)
    (χ : PairCharacter P₁) (hχ : χ.differential = N.shiftTrace π u)
    (X : Representations.{0} P') (hi : X.IsIrreducible)
    (hl : F.IsLowestOnModule X d.lowestWeight)
    (e : pairCharacterTwist χ (π.pull X) ≅ J) (hs : N.InInducedSeries d X) :
    InducedUnitarySummand f j Z u d := by
  obtain ⟨b,hb,he⟩ := (M.replaceFirst e).first_factor_injection hw
  refine ⟨A',l,_,_,_,_,P',R',F,N,X,std,cls,hi,hs,hl,b,?_,?_⟩
  · letI := hi.1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    intro hz
    exact hv (hb ((LinearMap.congr_fun hz v).trans (map_zero b).symm))
  intro x v
  have h := he x v
  change b ((pairCharacterTwist χ (π.pull X)).action x v) =
    Z.action (M.map.lie (x,0)) (b v) at h
  rw [pairCharacterTwist_action,map_add,map_smul,hχ,N.shiftTrace_apply,hπ,hj] at h
  have heq : N.lie.symm (f x) = π.lie x := by rw [← hπ,N.lie.symm_apply_apply]
  rw [heq]
  exact h

end ClassicalFPP.SectionSeven.LeviCover
