import ClassicalFPP.SectionFiveQuaternionicStandardDetection
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture
import ClassicalFPP.SectionFiveQuaternionicNormalizedEvaluation
import ClassicalFPP.OrdinaryCompactFixedFibreMaps
import ClassicalFPP.PositiveCompactHaarForm
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.SectionFiveQuaternionicRealPointSeparation
import ClassicalFPP.FiniteCoordinateHermitian
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.RationalCompactForms

/-! The actual evaluated noncompact action along the quaternionic deformation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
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
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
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
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
local notation "g" => ℂ ⊗[ℝ] g₀

private local instance noncompactComodule : TauCeti.Comodule ℂ A (P).p :=
  (P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
private local instance originalTensorComodule : TauCeti.Comodule ℂ A (U ⊗[ℂ] (P).p) :=
  TauCeti.Comodule.tensor ℂ A U (P).p

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- Evaluation of the actual noncompact action, written on U tensor p
in the order of the original detecting embedding. -/
def quaternionicResidualOrdinaryEvaluatedNoncompactAction
    (μ : Weight s) (x : Fin s → ℝ)
    (ℓ : Module.Dual ℂ (Z μ).V)
    (j : letI := (S μ x).coaction; Hom ℂ A U (S μ x).V) :
    Module.Dual ℂ (U ⊗[ℂ] (P).p) :=
  letI := (S μ x).coaction
  ((ℓ.comp ((N).parameterEvaluation (P).preservesBracket (χ μ x) (Z μ))).comp
    ((TensorProduct.lift ((S μ x).action.toLinearMap)).comp
      (TensorProduct.map (P).p.subtype j.toLinearMap))).comp
      (TensorProduct.comm ℂ U (P).p).toLinearMap

/-- The original trace evaluation is exactly the change of the evaluated
noncompact action on matched compact maps. -/
theorem quaternionicResidualOrdinaryEvaluatedNoncompactAction_sub
    (μ : Weight s) (D₀ : QuaternionicDeformationParameters s m μ)
    (v : ℝ) (ℓ : Module.Dual ℂ (Z μ).V)
    (j₀ : letI := (S μ D₀.exponents).coaction; Hom ℂ A U (S μ D₀.exponents).V)
    (jᵥ : letI := (S μ (D₀.exponentsAt v)).coaction; Hom ℂ A U (S μ (D₀.exponentsAt v)).V)
    (he : ∀ u, (N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ) (j₀ u) =
      (N).parameterEvaluation (P).preservesBracket (χ μ (D₀.exponentsAt v)) (Z μ) (jᵥ u)) :
    letI := (S μ D₀.exponents).coaction
    quaternionicResidualOrdinaryEvaluatedNoncompactAction n m δ μ (D₀.exponentsAt v) ℓ jᵥ -
      quaternionicResidualOrdinaryEvaluatedNoncompactAction n m δ μ D₀.exponents ℓ j₀ =
      (v : ℂ) • ℓ.comp (quaternionicOriginalMovingEvaluation s m D₀.moving
        (((N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ)).comp j₀.toLinearMap)) := by
  letI := (S μ D₀.exponents).coaction
  letI := (S μ (D₀.exponentsAt v)).coaction
  apply TensorProduct.ext'
  intro u X
  change ℓ ((N).parameterEvaluation (P).preservesBracket (χ μ (D₀.exponentsAt v)) (Z μ)
      ((S μ (D₀.exponentsAt v)).action X.val (jᵥ u))) -
    ℓ ((N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ)
      ((S μ D₀.exponents).action X.val (j₀ u))) = _
  have h := D₀.normalizedStandardEvaluation_action_sub v j₀ jᵥ he X.val u
  exact (map_sub ℓ _ _).symm.trans ((congrArg ℓ h).trans
    ((congrArg ℓ (mul_smul (v : ℂ) (quaternionicMovingBlockTrace m D₀.moving X.val)
      ((N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ) (j₀ u)))).trans
      (map_smul ℓ (v : ℂ) _)))


/-- Every nonzero original lowest-type map supplies one original detecting
neighbour and one inducing functional detecting the actual evaluated action
for every nonzero displacement. The matched compact maps are constructed
by fixed-fibre Frobenius reciprocity. -/
theorem quaternionicResidualOrdinaryStandardMap_exists_action_detection
    (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (D₀ : QuaternionicDeformationParameters s m μ) :
    letI := (S μ D₀.exponents).coaction
    ∀ (j₀ : Hom ℂ A U (S μ D₀.exponents).V), j₀ ≠ 0 →
      ∃ σ : Fin s ⊕ Fin s,
        (Antitone (minusculeShift μ σ) ∧ ∀ i, 0 ≤ minusculeShift μ σ i) ∧
        (if ∃ i ∈ D₀.moving, μ i = 1 then
          ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ i, R < i → μ i ≠ 1
         else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ i, i < R → μ i ≠ 0) ∧
        ∃ θ : CompactType A₀,
          (D).IsHighestWeight θ
            (originalQuaternionicCompactWeightEquiv (s + m) s
              (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
                minusculeRowWeight (fun i ↦ (μ i : ℂ)) + minusculeSignedWeight σ)) ∧
          (D).IsNeighbor δ θ ∧
          (letI := θ.action
           ∃ H : Hom ℂ A (Fin θ.dim → ℂ) (U ⊗[ℂ] (P).p),
             ∃ ℓ : Module.Dual ℂ (Z μ).V,
               ∃ j : ∀ v : ℝ, letI := (S μ (D₀.exponentsAt v)).coaction;
                   Hom ℂ A U (S μ (D₀.exponentsAt v)).V,
                 (∀ v u, (N).parameterEvaluation (P).preservesBracket
                   (χ μ (D₀.exponentsAt v)) (Z μ) (j v u) =
                     (N).parameterEvaluation (P).preservesBracket
                       (χ μ D₀.exponents) (Z μ) (j₀ u)) ∧
                 ∀ (v : ℝ), v ≠ 0 →
                   (quaternionicResidualOrdinaryEvaluatedNoncompactAction n m δ μ
                     (D₀.exponentsAt v) ℓ (j v) -
                    quaternionicResidualOrdinaryEvaluatedNoncompactAction n m δ μ
                      D₀.exponents ℓ j₀).comp H.toLinearMap ≠ 0) := by
  letI := (S μ D₀.exponents).coaction
  intro j₀ hj₀
  have hd := quaternionicResidualOrdinaryStandardMap_exists_detecting_neighbor
    n m δ μ hμ hδ D₀.moving D₀.moving_nonempty D₀.moving_degree D₀.exponents j₀ hj₀
  let σ := Classical.choose hd
  let hs := Classical.choose_spec hd
  let θ := Classical.choose hs.2.2
  let ht := Classical.choose_spec hs.2.2
  letI := θ.action
  let H := Classical.choose ht.2.2
  have hne := Classical.choose_spec ht.2.2
  let E := quaternionicOriginalMovingEvaluation s m D₀.moving
    (((N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ)).comp j₀.toLinearMap)
  have hw : ∃ w, E (H w) ≠ 0 := by
    by_contra! hz
    apply hne
    exact LinearMap.ext fun w ↦ hz w
  let w := Classical.choose hw
  let hdual := Module.Projective.exists_dual_ne_zero ℂ (Classical.choose_spec hw)
  let ℓ := Classical.choose hdual
  have hℓ := Classical.choose_spec hdual
  have hmaps (v : ℝ) := quaternionicResidualOrdinaryStandardModule_exists_compactEquiv
    s m μ D₀.exponents (D₀.exponentsAt v)
  let F (v : ℝ) := Classical.choose (hmaps v)
  let j (v : ℝ) : letI := (S μ (D₀.exponentsAt v)).coaction;
      Hom ℂ A U (S μ (D₀.exponentsAt v)).V :=
    letI := (S μ (D₀.exponentsAt v)).coaction
    (F v).comp j₀
  have hj (v : ℝ) (u : U) :
      (N).parameterEvaluation (P).preservesBracket (χ μ (D₀.exponentsAt v)) (Z μ) (j v u) =
        (N).parameterEvaluation (P).preservesBracket (χ μ D₀.exponents) (Z μ) (j₀ u) :=
    (Classical.choose_spec (hmaps v)).2 (j₀ u)
  refine ⟨σ, hs.1, hs.2.1, θ, ht.1, ht.2.1, H, ℓ, j, hj, ?_⟩
  intro v hv
  have hsub := quaternionicResidualOrdinaryEvaluatedNoncompactAction_sub
    n m δ μ D₀ v ℓ j₀ (j v) (fun u ↦ (hj v u).symm)
  intro hz
  have he := (LinearMap.congr_fun hsub (H w)).symm.trans (LinearMap.congr_fun hz w)
  change (v : ℂ) • ℓ (E (H w)) = 0 at he
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr hv) hℓ) he

end ClassicalFPP.SectionFive
