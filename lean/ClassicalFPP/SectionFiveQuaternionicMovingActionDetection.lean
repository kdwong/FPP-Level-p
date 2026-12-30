import ClassicalFPP.SectionFiveQuaternionicMovingActionTensor

/-! Detection before applying the original inducing evaluation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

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

section CompactMovingActionIdentities

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

attribute [local irreducible] quaternionicResidualOrdinaryMovingActionTensor
set_option maxHeartbeats 1800000

/-- The canonical original detecting neighbour detects the actual moving
action on the common compact realization. The evaluation hypothesis is
the identity supplied by the constructed symmetric compact family. -/
theorem quaternionicResidualOrdinaryMovingAction_exists_detecting_neighbor
    (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (F : QuaternionicDeformationParameters s m μ)
    (π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S μ (F.exponentsAt 0)).V)
    (hEval : ∀ (X : g) u,
      (N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ)
          (π 1 X u - π 0 X u) =
        quaternionicMovingBlockTrace m F.moving X •
          (N).parameterEvaluation (P).preservesBracket (χ μ (F.exponentsAt 0)) (Z μ) u) :
    letI := (S μ (F.exponentsAt 0)).coaction
    ∀ (j : Hom ℂ A U (S μ (F.exponentsAt 0)).V), j ≠ 0 →
      ∃ σ : Fin s ⊕ Fin s,
        (Antitone (minusculeShift μ σ) ∧ ∀ i, 0 ≤ minusculeShift μ σ i) ∧
        (if ∃ i ∈ F.moving, μ i = 1 then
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
             (quaternionicResidualOrdinaryMovingActionTensor n m δ μ F π j.toLinearMap).comp
               H.toLinearMap ≠ 0) := by
  letI := (S μ (F.exponentsAt 0)).coaction
  intro j hj
  have detected := quaternionicResidualOrdinaryStandardMap_exists_detecting_neighbor
    n m δ μ hμ hδ F.moving F.moving_nonempty F.moving_degree (F.exponentsAt 0) j hj
  let θ := detected.choose_spec.2.2.choose
  have hθ := detected.choose_spec.2.2.choose_spec
  letI := θ.action
  let H := hθ.2.2.choose
  have hne := hθ.2.2.choose_spec
  refine ⟨detected.choose, detected.choose_spec.1, detected.choose_spec.2.1, θ,
    hθ.1, hθ.2.1, H, ?_⟩
  intro hz
  apply hne
  have h := movingActionTensor_evaluation n m δ μ F π hEval j.toLinearMap
  apply LinearMap.ext
  intro w
  exact (LinearMap.congr_fun h (H w)).symm.trans
    ((congrArg ((N).parameterEvaluation (P).preservesBracket
      (χ μ (F.exponentsAt 0)) (Z μ)) (LinearMap.congr_fun hz w)).trans
        (map_zero _))

end CompactMovingActionIdentities
end ClassicalFPP.SectionFive
