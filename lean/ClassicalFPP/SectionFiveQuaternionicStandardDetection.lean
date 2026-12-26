import ClassicalFPP.SectionFiveQuaternionicOriginalDetection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The original detecting neighbour for every nonzero compact standard-module map. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (n m : ℕ)
local notation "s" => n + 1
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "H₀" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (quaternionicResidualRegularParameters s)
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H₀).hom
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : AddCommMonoid (P).k := (P).k.toSubmodule.addCommMonoid
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m
local notation "S" μ:max x:max => (((N).parameterFunctor (χ μ x) (P).preservesBracket).obj (Z μ))

/-- Fixed-fibre Frobenius reciprocity transfers the constructed detecting
neighbour to every actual nonzero compact map into the original normalized
standard module. Evaluation is the prescribed induction evaluation. -/
theorem quaternionicResidualOrdinaryStandardMap_exists_detecting_neighbor
    (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1)
    (x : Fin s → ℝ) :
    letI := (S μ x).coaction
    ∀ (j : Hom ℂ A U (S μ x).V), j ≠ 0 →
      QuaternionicOriginalMovingDetected n m δ μ I
        (((N).parameterEvaluation (P).preservesBracket (χ μ x) (Z μ)).comp j.toLinearMap) := by
  letI := (S μ x).coaction
  intro j hj
  let hχ := quaternionicResidualOrdinaryStandardParameters_value s m μ x
  let F := (N).parameterEvaluationFixedFibre (P).preservesBracket (χ μ x) (Z μ) δ.action hχ
  have hF := (N).parameterEvaluationFixedFibre_bijective (P).preservesBracket
    (χ μ x) (Z μ) δ.action hχ
    (quaternionicResidualOrdinaryParameterEvaluation_bijective s m
      (quaternionicResidualRegularParameters s) (χ μ x) (Z μ) δ.action)
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  let f := F j
  have hf : f ≠ 0 := by
    intro hz
    apply hj
    apply hF.1
    exact hz.trans F.map_zero.symm
  have he : f.toLinearMap =
      ((N).parameterEvaluation (P).preservesBracket (χ μ x) (Z μ)).comp j.toLinearMap := by
    apply LinearMap.ext
    intro u
    exact (N).parameterEvaluationFixedFibre_apply (P).preservesBracket
      (χ μ x) (Z μ) δ.action hχ j u
  have hd := quaternionicResidualOrdinaryHom_exists_detecting_neighbor
    n m δ μ hμ hδ I hI hdeg f hf
  simpa only [he] using hd

end ClassicalFPP.SectionFive
