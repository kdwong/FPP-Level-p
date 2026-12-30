import ClassicalFPP.SectionFiveQuaternionicProductMovingDetection
import ClassicalFPP.SectionFiveQuaternionicOriginalDetectingNeighbor

/-! Construction of the original detecting compact neighbour in Proposition 5.3. -/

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
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
private local instance noncompactComodule : TauCeti.Comodule ℂ A (P).p :=
  (P).noncompactAdjointComodule (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
private local instance originalTensorComodule : TauCeti.Comodule ℂ A (U ⊗[ℂ] (P).p) := TauCeti.Comodule.tensor ℂ A U (P).p

/-- A prescribed original compact neighbour, with the canonical signed
highest-weight change and nonzero evaluation on the literal U tensor p. -/
def QuaternionicOriginalMovingDetected (μ : Weight s) (I : Finset (Fin s))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : U →ₗ[ℂ] W) : Prop :=
    ∃ σ : Fin s ⊕ Fin s,
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ θ : CompactType A₀,
        (D).IsHighestWeight θ
          (originalQuaternionicCompactWeightEquiv (s + m) s
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
              minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ)) ∧
        (D).IsNeighbor δ θ ∧
        (letI := θ.action
         ∃ H : Hom ℂ A (Fin θ.dim → ℂ) (U ⊗[ℂ] (P).p),
           (quaternionicOriginalMovingEvaluation s m I f).comp H.toLinearMap ≠ 0)

private theorem originalDetection_of_product
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (μ : Weight s) (I : Finset (Fin s))
    (e : U ≃ₗ[ℂ] (Fin η.dim → ℂ))
    (he : ∀ (k : A →ₐ[ℂ] ℂ) (u : U),
      e (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (e u))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : U →ₗ[ℂ] W)
    (hd : QuaternionicProductMovingDetected n m η μ I (f.comp e.symm.toLinearMap)) :
    QuaternionicOriginalMovingDetected n m δ μ I f := by
  let σ := hd.choose
  have hσ := hd.choose_spec.1
  have hc := hd.choose_spec.2.1
  let θ := hd.choose_spec.2.2.choose
  have hθ := hd.choose_spec.2.2.choose_spec.1
  letI := θ.action
  let G := hd.choose_spec.2.2.choose_spec.2.choose
  have hn := hd.choose_spec.2.2.choose_spec.2.choose_spec
  let hsource := quaternionicMovingTensorSource_constructs_neighbor
    s m δ η (D) e he I f θ G hn
  exact ⟨σ, hσ, hc, θ, hθ, hsource.choose_spec.1, hsource.choose, hsource.choose_spec.2⟩

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- Every nonzero actual Frobenius map from the original compact type
(0 | μ) constructs an original compact neighbour with the prescribed
canonical first-box/signed-shift highest weight and nonzero ACTUAL moving
evaluation. No factor identification, positive form, quotient functional,
or detecting projection is assumed. -/
theorem quaternionicResidualOrdinaryHom_exists_detecting_neighbor
    (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z μ).coaction
    ∀ (f : Hom ℂ B U (Z μ).V), f ≠ 0 →
      QuaternionicOriginalMovingDetected n m δ μ I f.toLinearMap := by
  let hfactor := quaternionicResidualOrdinaryHom_exists_product_moving_type n m δ μ hμ hδ I hI hdeg
  let η := hfactor.choose
  let e := hfactor.choose_spec.choose
  have hE := hfactor.choose_spec.choose_spec.1
  have hd := hfactor.choose_spec.choose_spec.2
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  exact originalDetection_of_product n m δ η μ I e hE f.toLinearMap (hd f hf)

end ClassicalFPP.SectionFive
