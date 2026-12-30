import ClassicalFPP.AlgebraicKnappStein
import AlgebraicFPP.Symplectic.ChamberFrobeniusMap
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction

/-! The normalized rank-one restriction and evaluation at the identity. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

variable (KS : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam F.exponentsAt))
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))

theorem hCoefficientOne {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ g) (a : QuaternionicOrdinaryChamber s) (z : (chamberFamily t.val a).V) :
    quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i z 1 =
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a z := by
  let r := (chamberFamily t.val a).action.comp i
  exact congrArg (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
    (LinearMap.congr_fun (map_one (lift ℂ r)) z)

theorem hImageEvaluation {U V W Z : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (R : U →ₗ[ℂ] W) (T : V →ₗ[ℂ] Z) (A : U →ₗ[ℂ] V)
    (h : R.ker ≤ (T.rangeRestrict.comp A).ker) (z : U) :
    ((R.ker.liftQ (T.rangeRestrict.comp A) h).comp R.quotKerEquivRange.symm.toLinearMap)
      ⟨R z, R.mem_range_self z⟩ = ⟨T (A z), T.mem_range_self _⟩ :=
  congrArg (R.ker.liftQ (T.rangeRestrict.comp A) h)
    (R.quotKerEquivRange_symm_apply_image z (R.mem_range_self z))

theorem hRestrictionOperatorEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
    (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
        (Representations.linearMap (KS.operator t.val a b h))).ker) :
    let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
    let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
    let A := Representations.linearMap (KS.operator t.val a b h)
    let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b (KS.operator t.val a b h) i hlocal
    ∀ z, J ⟨R z, R.mem_range_self z⟩ = ⟨T (A z), T.mem_range_self (A z)⟩ := by
  intro R T A J z
  have hQ : R.ker ≤ (T.rangeRestrict.comp A).ker := by
    intro w hw
    exact Subtype.ext (hlocal hw)
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  exact hImageEvaluation R T A hQ z

theorem hRestrictionOperatorScaledEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
    (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
        (Representations.linearMap (KS.operator t.val a b h))).ker) (c : ℂ) :
    let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
    let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
    let A := Representations.linearMap (KS.operator t.val a b h)
    let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
      (KS.operator t.val a b h) i hlocal
    ∀ z, ((c • J) ⟨R z, R.mem_range_self z⟩).val = T ((c • A) z) := by
  intro R T A J z
  change c • (J ⟨R z, R.mem_range_self z⟩).val = T (c • A z)
  rw [map_smul]
  exact congrArg (fun w ↦ c • w)
    (congrArg Subtype.val (hRestrictionOperatorEvaluation F t KS i a b h hlocal z))

theorem hLocalLowestNormalizedEvaluation {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ g) (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
    (hlocal : (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i).comp
        (Representations.linearMap (KS.operator t.val a b h))).ker) (c : ℂ)
    (hnormalized :
      letI := δ.action
      letI := (chamberFamily t.val a).coaction
      letI := (chamberFamily t.val b).coaction
      let A := Representations.toComoduleHom (Representations.morphism_intertwines (KS.operator t.val a b h))
      ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
        compactChamberFrobeniusMap F t δ b ((c⁻¹ • A).comp f) v =
          compactChamberFrobeniusMap F t δ a f v) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
    let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
      (KS.operator t.val a b h) i hlocal
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
      let z := f ((pointRepresentation δ.action) (chamberCompactReordering m b) v)
      ((c⁻¹ • J) ⟨R z, R.mem_range_self z⟩).val 1 = compactChamberFrobeniusMap F t δ a f v := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  letI := (chamberFamily t.val b).coaction
  intro R J f v z
  let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
  let A := Representations.linearMap (KS.operator t.val a b h)
  calc
    ((c⁻¹ • J) ⟨R z, R.mem_range_self z⟩).val 1 = T ((c⁻¹ • A) z) 1 :=
      congrArg (fun w : UniversalEnvelopingAlgebra ℂ l →ₗ[ℂ]
        (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) ↦ w 1)
          (hRestrictionOperatorScaledEvaluation F t KS i a b h hlocal c⁻¹ z)
    _ = quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) b ((c⁻¹ • A) z) :=
      hCoefficientOne F t i b ((c⁻¹ • A) z)
    _ = compactChamberFrobeniusMap F t δ a f v := by
      change compactChamberFrobeniusMap F t δ b
        ((c⁻¹ • Representations.toComoduleHom
          (Representations.morphism_intertwines (KS.operator t.val a b h))).comp f) v = _
      exact hnormalized f v

end ClassicalFPP.SectionFive.Chamber
