import AlgebraicFPP.Symplectic.QuaternionicCanonicalMember
import AlgebraicFPP.Symplectic.QuaternionicRetainedMember
import AlgebraicFPP.Symplectic.QuaternionicChamberSelection
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionFiveQuaternionicProposition52

/-! Proposition 5.2, the residual member for the given Harish–Chandra module. -/
noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing


open CategoryTheory
local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)
local notation "c" => quaternionicContentCoordinates α β



local notation "leftBound" =>
  (Nat.add_sub_of_le (retainedRank_bounds (ho).2.1 (ho).2.2).2.1).le.trans (zeroLength_le γ)
local notation "tailAxes" => o.axes (leftBound) (ht)

local notation "pr" => originalQuaternionicSymplecticCartanPair ((s)+(m)) (s)
local notation "Dr" => originalQuaternionicCompactWeightData ((s)+(m)) (s)

/-- The conclusion about the retained constituent of (12), for the
order of rows specified by $o$ and the paired parameters $f$. -/
def RetainedConstituent (f : CartanData) : Prop :=
    let h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
    ∃ x : Fin (s) → ℝ, ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x ∧
      (∀ i, 0 ≤ x i) ∧ HasRetainedFactor α β hα hβ X μ h23 o x ∧
      ∃ (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((s)+(m)) (s)))
        (J : Representations.{0} (pr).pairCoordinates),
        let T := quaternionicResidualOrdinaryStandardModule (s) (m) (lam) x
        (Dr).IsHighestWeight δ (originalQuaternionicRowWeight ((s)+(m)) (s) 0 (lam)) ∧
        LowestOnce (s) (m) δ T ∧
        HasQuaternionicParameter (p := (s)+(m)) (q := s) J
          ((f.restrict (retainedSet γ η)).orient o.swapped) ∧
        (0 < (s)+(m) → ZeroFactor X μ (originalQuaternionicRowWeight p q α β) h23 (tailAxes) J) ∧
        J.IsIrreducible ∧ J.IsSubquotient T ∧ δ.Occurs J.coaction ∧
        (∀ w, J.IsSubquotient (quaternionicChamberStandardModule (s) (m) (lam) x w)) ∧
        ∀ Y : Representations.{0} (pr).pairCoordinates, Y.IsIrreducible →
          Representations.IsSubquotient Y T → δ.Occurs Y.coaction → Nonempty (J ≅ Y)

include hX hlow hμ in
/-- In either ordering of the two rows, the retained factor of the given
module has the real exponents attached to its paired contents. In the
induction (12) it is the unique simple constituent containing the
prescribed lowest type, with the same selection in every chamber. No crossing or spectral gap is assumed. -/
theorem proposition52_retained_constituent
    (hord : OrdinaryCorrespondenceStatement)
    (hKS : QuaternionicStandardIntertwinersStatement.{0})
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) :
    RetainedConstituent α β hα hβ X μ o f := by
  unfold RetainedConstituent
  intro h23
  have rows : f.Rows (c) := by
    obtain ⟨_,_,_,hr,_⟩ := hf
    exact hr
  obtain ⟨x,lines,hx,hJ⟩ := retained_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows
  have hk := retained_weight_bound (ho).2.1 (ho).2.2
  obtain ⟨δ,hδ⟩ := exists_originalQuaternionic_zero_left_highest_row
    ((s)+(m)) (s) (Nat.le_add_right _ _) (lam) hk.1
  obtain ⟨J,hparam,⟨ch,hch⟩,hoJ,hfactor⟩ :=
    retained_inducing_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows x lines δ hδ
  obtain ⟨hsub,hall,hu⟩ := canonical_chamber_member (s) (m) (lam) x hKS hx hk.1 hk.2
    δ hδ ch J hparam.1 hch hoJ
  have hl := quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one
    (s) (m) δ (lam) x hδ hk.1 hk.2
  exact ⟨x,lines,hx,hJ,δ,J,hδ,hl,hparam,hfactor,hparam.1,hsub,hoJ,hall,hu⟩

end ClassicalFPP.SectionFive
