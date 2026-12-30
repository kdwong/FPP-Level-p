import ClassicalFPP.AlgebraicKnappStein
import AlgebraicFPP.Symplectic.ChamberFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMultiplicityOne

/-! Normalization on the lowest type at a regular chamber transition. -/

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

theorem hCompactChamberFrobeniusSmul
    («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a : QuaternionicOrdinaryChamber s) :
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    ∀ (c : ℂ) (f : TauCeti.Comodule.Hom ℂ globalCoordinates
      (Fin «η».dim → ℂ) (chamberFamily t.val a).V) (v : Fin «η».dim → ℂ),
      compactChamberFrobeniusMap F t «η» a (c • f) v =
        c • compactChamberFrobeniusMap F t «η» a f v := by
  letI := «η».action
  letI := (chamberFamily t.val a).coaction
  intro c f v
  change quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
      (c • f ((pointRepresentation «η».action) (chamberCompactReordering m a) v)) = _
  exact map_smul _ _ _

variable
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
variable (KS : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam F.exponentsAt))
variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)
    (hChamberLowestMultiplicity : ∀ (v : ℝ) (a : QuaternionicOrdinaryChamber s),
        letI := δ.action
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt v a).coaction
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (Fin δ.dim → ℂ) (quaternionicChamberStandardFamily s m lam F.exponentsAt v a).V) = 1)
    (hRootLowestNonzero : ∀ (u : Set.Ici (0 : ℝ)) (a b : QuaternionicOrdinaryChamber s)
        (h : KS.regular u.val a b),
        letI := δ.action
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val b).coaction
        ∃ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) (Fin δ.dim → ℂ) (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V,
          (Representations.toComoduleHom (Representations.morphism_intertwines
            (KS.operator u.val a b h))).comp f ≠ 0)

private theorem lowestFrobeniusScalar {W : Type} [AddCommGroup W] [Module ℂ W]
    (f g : W) (hf : f ≠ 0) (hg : g ≠ 0) (h₁ : Module.finrank ℂ W = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ c • f = g := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp h₁ g
  exact ⟨c, fun e ↦ hg (hc.symm.trans ((congrArg (fun a : ℂ ↦ a • f) e).trans
    (zero_smul ℂ f))), hc⟩

include hδ hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero

set_option maxHeartbeats 2250000 in
theorem hLowestFrobeniusNormalization (a b : QuaternionicOrdinaryChamber s)
    (h : KS.regular t.val a b) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    let A := Representations.toComoduleHom (Representations.morphism_intertwines (KS.operator t.val a b h))
    ∃ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) (c : ℂ),
      f ≠ 0 ∧ A.comp f ≠ 0 ∧ c ≠ 0 ∧
      Function.Surjective (compactChamberFrobeniusMap F t δ a f) ∧
      ∀ (f' : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
        compactChamberFrobeniusMap F t δ b (A.comp f') v =
          c • compactChamberFrobeniusMap F t δ a f' v := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  letI := (chamberFamily t.val b).coaction
  intro A
  obtain ⟨f, hAf⟩ := hRootLowestNonzero t a b h
  have hf : f ≠ 0 := by
    intro hzero
    apply hAf
    rw [hzero]
    exact TauCeti.Comodule.Hom.comp_zero _
  let g := A.comp f
  let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
  letI : CommRing B := inferInstance
  letI : Algebra ℂ B := inferInstance
  letI : Module ℂ B := Algebra.toModule
  letI : HopfAlgebra ℂ B := inferInstance
  let r := (quaternionicLieCentralizerRestriction (s + m) s
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
      (quaternionicResidualRegularParameters s))).hom
  let d := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom δ.action
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  letI := d
  letI := Z.coaction
  let φa : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V :=
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose
  let φb : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V :=
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ b g).choose
  have hφa : φa ≠ 0 := (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose_spec.2 hf
  have hφb : φb ≠ 0 := (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ b g).choose_spec.2 hAf
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have hdimension : Module.finrank ℂ
      (TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V) = 1 :=
    quaternionicResidualOrdinaryHom_finrank_eq_one s m δ lam hδ
  obtain ⟨c, hc₀, hc⟩ := lowestFrobeniusScalar φa φb hφa hφb hdimension
  have hsurj : Function.Surjective φa :=
    quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam d φa hφa
  have hchosen (v : Fin δ.dim → ℂ) : compactChamberFrobeniusMap F t δ b g v =
      c • compactChamberFrobeniusMap F t δ a f v := by
    have he : c • C (φa v) = C (φb v) := by
      calc
        c • C (φa v) = C (c • φa v) := (map_smul C c (φa v)).symm
        _ = C ((c • φa) v) := rfl
        _ = C (φb v) := congrArg
          (fun ψ : TauCeti.Comodule.Hom ℂ B (Fin δ.dim → ℂ) Z.V ↦ C (ψ v)) hc
    exact ((hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ b g).choose_spec.1 v).symm.trans
      (he.symm.trans (congrArg (fun w ↦ c • w)
        ((hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose_spec.1 v)))
  refine ⟨f, c, hf, hAf, hc₀, ?_, ?_⟩
  · intro z
    obtain ⟨v, hv⟩ := hsurj (C.symm z)
    refine ⟨v, ?_⟩
    exact ((hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective δ a f).choose_spec.1 v).symm.trans
      ((congrArg C hv).trans (C.apply_symm_apply z))
  · intro f' v
    letI : AddCommGroup (TauCeti.Comodule.Hom ℂ globalCoordinates
        (Fin δ.dim → ℂ) (chamberFamily t.val a).V) := Module.addCommMonoidToAddCommGroup ℂ
    obtain ⟨d₀, hd₀⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp
      (hChamberLowestMultiplicity t.val a) f'
    have hcomp : A.comp (d₀ • f) = d₀ • (A.comp f) := by
      ext z
      exact map_smul A d₀ (f z)
    have hz : A.comp f' = d₀ • g := (congrArg A.comp hd₀.symm).trans hcomp
    exact (congrArg (fun z ↦ compactChamberFrobeniusMap F t δ b z v) hz).trans <|
      (hCompactChamberFrobeniusSmul F t δ b d₀ g v).trans <|
        (congrArg (fun w ↦ d₀ • w) (hchosen v)).trans <|
          (smul_comm d₀ c _).trans <| congrArg (fun w ↦ c • w)
            ((hCompactChamberFrobeniusSmul F t δ a d₀ f v).symm.trans
              (congrArg (fun z ↦ compactChamberFrobeniusMap F t δ a z v) hd₀))


theorem hLowestFrobeniusNormalized (a b : QuaternionicOrdinaryChamber s)
    (h : KS.regular t.val a b) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    let A := Representations.toComoduleHom (Representations.morphism_intertwines (KS.operator t.val a b h))
    ∃ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) (c : ℂ),
      f ≠ 0 ∧ c ≠ 0 ∧ Function.Surjective (compactChamberFrobeniusMap F t δ a f) ∧
      ∀ (f' : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
        compactChamberFrobeniusMap F t δ b ((c⁻¹ • A).comp f') v =
          compactChamberFrobeniusMap F t δ a f' v := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  letI := (chamberFamily t.val b).coaction
  intro A
  obtain ⟨f, c, hf, _, hc, hsurj, hscale⟩ := hLowestFrobeniusNormalization F t δ hδ KS hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero a b h
  refine ⟨f, c, hf, hc, hsurj, ?_⟩
  intro f' v
  have hcomp : (c⁻¹ • A).comp f' = c⁻¹ • (A.comp f') := by
    ext z
    rfl
  rw [hcomp, hCompactChamberFrobeniusSmul, hscale f' v, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

end ClassicalFPP.SectionFive.Chamber
