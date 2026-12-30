import AlgebraicFPP.Symplectic.QuaternionicPermutedLowest
import AlgebraicFPP.Symplectic.QuaternionicRetainedMember
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionFiveQuaternionicProposition52

/-! The constituent of the normalized induction (12) for the minimal parabolic
of the retained datum. -/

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

/-- The real exponents are labelled by the retained lines. A signed permutation
specifies the order and orientation of the split axes for the parabolic.
The prescribed type is lowest and has multiplicity one for every ordering.
The retained module is the unique constituent containing it for the specified parabolic. -/
def OrderedRetainedConstituent (f : CartanData) : Prop :=
    let h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
    ∃ x : Fin (s) → ℝ, ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x ∧
      (∀ i, 0 ≤ x i) ∧ HasRetainedFactor α β hα hβ X μ h23 o x ∧
      ∃ (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((s)+(m)) (s)))
        (J : Representations.{0} (pr).pairCoordinates) (ch : QuaternionicOrdinaryChamber (s)),
        let T := quaternionicChamberStandardModule (s) (m) (lam) x ch
        (Dr).IsHighestWeight δ (originalQuaternionicRowWeight ((s)+(m)) (s) 0 (lam)) ∧
        (∀ b : QuaternionicOrdinaryChamber (s),
          let S := quaternionicChamberStandardModule (s) (m) (lam) x b
          letI := δ.action
          letI := S.coaction
          (Dr).IsLowest S.coaction δ ∧
            Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra
              ((s)+(m)) (s)) (Fin δ.dim → ℂ) S.V) = 1) ∧
        HasQuaternionicParameter (p := (s)+(m)) (q := s) J
          ((f.restrict (retainedSet γ η)).orient o.swapped) ∧
        (0 < (s)+(m) → ZeroFactor X μ (originalQuaternionicRowWeight p q α β) h23 (tailAxes) J) ∧
        J.IsIrreducible ∧ J.IsSubquotient T ∧ δ.Occurs J.coaction ∧
        ∀ Y : Representations.{0} (pr).pairCoordinates, Y.IsIrreducible →
          Representations.IsSubquotient Y T → δ.Occurs Y.coaction → Nonempty (J ≅ Y)

set_option maxHeartbeats 3600000 in
include hX hlow hμ in
/-- The representation-theoretic assertion of Proposition 5.2 for fine rows. -/
theorem proposition52_ordinary_member
    (hord : OrdinaryCorrespondenceStatement)
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) :
    OrderedRetainedConstituent α β hα hβ X μ o f := by
  unfold OrderedRetainedConstituent
  intro h23
  have rows : f.Rows (c) := by
    obtain ⟨_,_,_,hr,_⟩ := hf
    exact hr
  refine (retained_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows).elim fun x block ↦ ?_
  have hk := retained_weight_bound (ho).2.1 (ho).2.2
  refine (exists_originalQuaternionic_zero_left_highest_row
    ((s)+(m)) (s) (Nat.le_add_right _ _) (lam) hk.1).elim fun δ hδ ↦ ?_
  have member := retained_inducing_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows x block.1 δ hδ
  refine member.elim fun J hJ ↦ hJ.2.1.elim fun ch hch ↦ ?_
  have lowest := ordered_chamber_lowest (s) (m) (lam) x δ hδ hk.1 hk.2
  exact ⟨x,block.1,block.2.1,block.2.2,δ,J,ch,hδ,lowest,
    hJ.1,hJ.2.2.2,hJ.1.1,hch,hJ.2.2.1, fun Y hi hy hyδ ↦
      ordered_chamber_unique (s) (m) (lam) x δ hδ hk.1 hk.2 ch hJ.1.1 hch hJ.2.2.1 hi hy hyδ⟩

end ClassicalFPP.SectionFive
