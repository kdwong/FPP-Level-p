import AlgebraicFPP.Symplectic.QuaternionicChamberCriterion
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import ClassicalFPP.SectionFiveQuaternionicRationalGallery

/-! Injectivity on the detecting type along the remaining chamber crossings. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
set_option maxHeartbeats 1950000 in
theorem Chamber.injective_of_active_steps {s m : ℕ} [NeZero s] :
    let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
      ∀ (lam : Weight s)
      (F : QuaternionicDeformationParameters s m lam)
      (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
      (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
        (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)),
      let chamberFamily := quaternionicChamberStandardFamily s m lam F.exponentsAt
      let ζ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (fun i : Fin s ↦ if i ∈ F.moving then 1 else 0)
      ∀ (KS : AlgebraicKnappSteinFamily chamberFamily)
      (hKSforward : ∀ v a b,
          (∀ p q : Fin s ⊕ Fin s,
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q →
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p →
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt v) p ≤
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt v) q) →
          KS.regular v a b)
      (positiveChamber leviOpposite : QuaternionicOrdinaryChamber s)
      (hPositiveBackward : ∀ (t : Ray) (b : QuaternionicOrdinaryChamber s),
          KS.regular t.val b (quaternionicOppositeChamber s positiveChamber))
      (hLeviRemainingActive : ∀ (p q : Fin s ⊕ Fin s)
          (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading leviOpposite) p <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
          (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q <
              OrdinaryInduction.splitDiagonalWeights (R := ℝ)
                (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p),
          ζ p < ζ q)
      (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
          (u : Ray) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ globalCoordinates V),
          letI := c
          letI := (chamberFamily u.val a).coaction
          ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val a).V),
            (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
              quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)
      (hChamberLowestMultiplicity : ∀ (v : ℝ) (a : QuaternionicOrdinaryChamber s),
          letI := δ.action
          letI := (chamberFamily v a).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ globalCoordinates
            (Fin δ.dim → ℂ) (chamberFamily v a).V) = 1)
      (hRootLowestNonzero : ∀ (u : Ray) (a b : QuaternionicOrdinaryChamber s)
          (h : KS.regular u.val a b),
          letI := δ.action
          letI := (chamberFamily u.val a).coaction
          letI := (chamberFamily u.val b).coaction
          ∃ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily u.val a).V,
            (Representations.toComoduleHom (Representations.morphism_intertwines
              (KS.operator u.val a b h))).comp f ≠ 0),
      ∀ (t : Ray),
        (∀ (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
           (p q : Fin s ⊕ Fin s), Chamber.ActiveWall F t a b p q →
           Chamber.WallHasZeroKernel F t δ τ KS a b h) →
          letI := τ.action
          letI := (chamberFamily t.val leviOpposite).coaction
          letI := (chamberFamily t.val (quaternionicOppositeChamber s positiveChamber)).coaction
          Function.Injective (RationalComodule.postcompose (U := Fin τ.dim → ℂ)
            (Representations.toComoduleHom (Representations.morphism_intertwines
              (KS.operator t.val leviOpposite (quaternionicOppositeChamber s positiveChamber)
                (hPositiveBackward t _))))) := by
  classical
  intro globalCoordinates lam F δ hδ τ chamberFamily ζ KS hKSforward positiveChamber leviOpposite
  intro hPositiveBackward hLeviRemainingActive hChamberEvaluationInjective
  intro hChamberLowestMultiplicity hRootLowestNonzero t steps
  letI := τ.action
  obtain ⟨galleryLength,galleryChamber,hGalleryFirstExact,hGalleryLastExact,
      hGalleryRegular,hGallerySteps⟩ :=
    Chamber.exists_active_gallery F t positiveChamber leviOpposite
      (KS.regular t.val) (hKSforward t.val) hLeviRemainingActive
  refine rationalMultiplicity_injective_of_regular_gallery
    (S := chamberFamily) (U := Fin τ.dim → ℂ) KS t.val galleryChamber hGalleryRegular
    ?_ hGalleryFirstExact hGalleryLastExact (hPositiveBackward t _)
  intro i
  obtain ⟨wallP,wallQ,hwall⟩ := hGallerySteps i
  have hreg := hGalleryRegular i.castSucc i.succ (Nat.le_succ i.val)
  refine Chamber.injective_of_wall_kernel F t δ hδ KS hChamberEvaluationInjective
    hChamberLowestMultiplicity hRootLowestNonzero τ _ _ hreg ?_
  exact steps _ _ hreg wallP wallQ hwall

end ClassicalFPP.SectionFive
