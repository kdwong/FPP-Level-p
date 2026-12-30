import AlgebraicFPP.UnitaryCompactDifferential
import AlgebraicFPP.UnitaryFactorNormalization
import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.CoveredTensorIso

/-! Identification of an oriented unitary constituent on a connected covering group.
The compact labels are translated simultaneously on the two rows. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates (ℂ ⊗[ℝ] A) g} [M.Presentation]
  (γ : PairConjugation M) (f : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (u : ℝ)
  (B : UnitaryBlockDatum p q) (hB : B.IsValid) (Y : Representations.{0} M)

/-- The prescribed constituent in the unitary parametrization of Section 3.
The lowest type has multiplicity one. No invariant form or sign on the
given constituent is specified. -/
def UnitaryFactorSelection : Prop :=
  ∃ F : UnitarySignatureContext M p q, F.conjugation = γ ∧
    (∀ w hw, UnitaryCompactHighest (p := p) (q := q)
      (fun t ↦ f (M.inclusion t)) u (F.compactType w hw) w) ∧
    F.ChainSigns ∧ F.IsLowest B B.lowestWeight ∧
    (F.compactType B.lowestWeight hB.2.2.2.2.2.2).OccursOnce (F.representation B).coaction ∧
    Nonempty (F.representation B ≅ Y)

variable {γ f u B hB Y}
variable {A₂ g₂ L l : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing L] [HopfAlgebra ℂ L]
  [LieRing g₂] [LieAlgebra ℂ g₂] [LieRing l] [LieAlgebra ℂ l]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation]
  {P : GKCoordinates L l} [P.Presentation]
  {γ₂ : PairConjugation N} {Γ : PairConjugation P}
  {W : Representations.{0} N} {Z : Representations.{0} P}

/-- The selected module may be used as the first factor without altering
the Lie algebra map. Its Hermitian form comes from the given ambient
form by restriction to the product and normalization on the lowest type. -/
theorem UnitaryFactorSelection.on_cover
    (sel : UnitaryFactorSelection γ f u B hB Y)
    (k : SectionFive.CompactRealization γ)
    (T : LeviCover Γ γ γ₂ Z Y W)
    (hi : Z.IsIrreducible) (H : Z.InvariantHermitianForm Γ) (hH : H.toForm.Nondegenerate) :
    ∃ (F : UnitarySignatureContext M p q)
      (T' : LeviCover Γ F.conjugation γ₂ Z (F.representation B) W),
      T'.map.lie = T.map.lie ∧ SectionFive.CompactRealization F.conjugation ∧
      (∀ w hw, UnitaryCompactHighest (p := p) (q := q)
        (fun t ↦ f (M.inclusion t)) u (F.compactType w hw) w) ∧
      F.ChainSigns ∧ ∃ H, F.Normalized B H := by
  obtain ⟨F,rfl,hw,hF,h₀,hm,⟨e⟩⟩ := sel
  let T' := T.replaceFirst e
  exact ⟨F,T',T.replaceFirst_lie e,k,hw,hF,F.normalized_of_factor k B hB h₀ hm T' hi H hH⟩

end ClassicalFPP
