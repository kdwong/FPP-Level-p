import AlgebraicFPP.Symplectic.ChamberRestrictionFormula

/-! Evaluation on the lowest compact type after reordering an adjacent pair. -/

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

theorem kernel_lowest_reordering {l : Type} [LieRing l] [LieAlgebra ℂ l]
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
    let R := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a i
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (v : Fin δ.dim → ℂ) (z : (chamberFamily t.val a).V), R z = R (f v) →
      Representations.linearMap (c⁻¹ • KS.operator t.val a b h) z = 0 →
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        (f ((pointRepresentation δ.action)
          (chamberCompactReordering m a * (chamberCompactReordering m b)⁻¹) v)) = 0 := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro R f v z he hz
  let J := quaternionicChamberRestrictionOperator s m lam F.exponentsAt t.val a b
    (KS.operator t.val a b h) i hlocal
  let T := quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val b i
  let k := chamberCompactReordering m b
  let p := pointRepresentation δ.action
  let u := p k⁻¹ v
  have hu : p k u = v :=
    LinearMap.congr_fun ((p.map_mul k k⁻¹).symm.trans
      ((congrArg p (mul_inv_cancel k)).trans p.map_one)) v
  have ha : p (chamberCompactReordering m a) u = p (chamberCompactReordering m a * k⁻¹) v := by
    rw [map_mul]
    rfl
  have hr : R.rangeRestrict (f (p k u)) = R.rangeRestrict z :=
    Subtype.ext ((congrArg (fun y ↦ R (f y)) hu).trans he.symm)
  let E := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
  have h₀ : ((c⁻¹ • J) (R.rangeRestrict z)).val 1 = 0 :=
    LinearMap.congr_fun ((hRestrictionOperatorScaledEvaluation F t KS i a b h hlocal c⁻¹ z).trans
      ((congrArg T hz).trans T.map_zero)) 1
  have h₁ := hLocalLowestNormalizedEvaluation F t KS δ i a b h hlocal c hnormalized f u
  exact (congrArg (fun w ↦ E (f w)) ha.symm).trans (h₁.symm.trans
    ((congrArg (fun w : R.range ↦ ((c⁻¹ • J) w).val 1) hr).trans h₀))

end ClassicalFPP.SectionFive.Chamber
