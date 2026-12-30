import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveCartanData
import ClassicalFPP.SectionFiveLeviFactors
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveUnitaryIntervals
import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminantComparison

/-! The lowest-type and ordinary-induction correspondences used for Sp(p,q).
The statements below are propositions. They quantify over all parameters,
independently of any gap or choice of a moving set. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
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

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

/-- The rows, the real infinitesimal character, and the pair multiset
of a lowest-type correspondent for the content parabolic. -/
def HasFineRows {p q : ℕ} (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair) (f : CartanData) : Prop :=
  ∃ i : Fin p ⊕ Fin q,
    let C := quaternionicContentBottomLayerCartan α β ha hb i
    let Q := quaternionicContentProperParabolic α β ha hb i
    let c := quaternionicContentCoordinates α β
    let b := originalQuaternionicFullWeightBasis p q
    ∃ Z : ABPTV.CorrespondingLeviDatum C X (originalQuaternionicRowWeight p q α β)
        (originalQuaternionicContentWeight p q α β),
      (∀ j, (b.repr (Z.parameter + Q.rhoU) j).im = 0) ∧
      f.Rows c ∧ f.Spectrum c (fun j ↦ (b.repr (Z.parameter + Q.rhoU) j).re)

/-- The intrinsic fine parameter of a simple module. The zero group
has empty Cartan, and no proper content parabolic is needed there. -/
def HasQuaternionicParameter {p q : ℕ} (Y : Representations.{0} (P[p,q]).pairCoordinates)
    (f : CartanData) : Prop :=
  Y.IsIrreducible ∧ ((p + q = 0 ∧ f.cartan = 0) ∨
    ∃ (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
      (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
      (μ : CompactType K[p,q]),
      Nonempty (Y ≅ ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X) ∧
      (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ ∧
      (D[p,q]).IsHighestWeight μ (originalQuaternionicRowWeight p q α β) ∧
      HasFineRows α β ha hb X f)

/-- SR–V, Proposition 4.2 and Theorem 4.3, for a compact residual
factor of trivial highest weight. The line parameter in Li–Paul–Tan–Zhu,
(2.6), (2.9), (2.11), is (k+1,2x). The irreducible module occurs as a
subquotient for some choice of chamber. -/
def OrdinaryCorrespondenceStatement : Prop :=
  ∀ {s m : ℕ} {J : Representations.{0} (P[s + m,s]).pairCoordinates} {f},
    HasQuaternionicParameter (p := s + m) (q := s) J f → f.lower = 0 →
    f.upper = Finset.univ.val.map (fun i : Fin m ↦ (i.val : ℝ) + 1) →
    ∀ (k : Fin s → ℕ) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
      f.pairs = Finset.univ.val.map (fun i ↦ (((k i : ℝ) + 1) / 2, x i)) →
      ∃ a : QuaternionicOrdinaryChamber s,
        Representations.IsSubquotient J (quaternionicChamberStandardModule s m k x a)

end ClassicalFPP.SectionFive
