import ClassicalFPP.SectionFiveQuaternionicSharedTensorPrefix
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCharacterLift
import ClassicalFPP.SectionFourReductiveProductWitness

/-! A nonzero actual inducing quotient supplies a prefix weight vector in the compact factor tensor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- In any rational factor decomposition of an original compact type, a
nonzero actual inducing quotient gives the nonzero prefix vector required
by the established diagonal weight bound. -/
theorem quaternionicResidualOrdinaryHom_prefix_vector
    (τ : CompactType A₁) (η : CompactType A₂) (δ : CompactType A₀)
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := c δ
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        ∀ j, j ≤ s →
          ((quaternionicCompactMatrixAction (s + m) τ.action (minusculePrefixElement (s + m) j).val).rTensor
            (Fin η.dim → ℂ) +
          (quaternionicCompactMatrixAction s η.action (minusculePrefixElement s j).val).lTensor
            (Fin τ.dim → ℂ)) w =
              (∑ i : Fin s, if i.val < j then (lam i : ℂ) else 0) • w := by
  letI := c δ
  letI := (Z lam).coaction
  intro f hf
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let F := hprod.choose
  have hF := hprod.choose_spec
  have hex := quaternionicResidualOrdinaryHom_lift_highest_character s m δ lam f hf
  let v := hex.choose
  have hv := hex.choose_spec
  let w := (hF.2 v).choose
  have hw : F w = v := (hF.2 v).choose_spec
  have hw0 : w ≠ 0 := fun hz ↦ hv.1 (hw.symm.trans ((congrArg F hz).trans (map_zero F)))
  let t := corestrictRationalComodule (φ).toCoalgHom (productRationalTensor τ.action η.action)
  have hchar (z : Fin s → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation s z) t w = (∏ i, (z i : ℂ) ^ lam i) • w := by
    apply hF.1
    let p := (quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp (r).toAlgHom
    have hp : atPoint (SectionFour.diagonalLaurentEvaluation s z) t w =
        atPoint p (productRationalTensor τ.action η.action) w :=
      (SectionFour.pairCoordinate_corestrict_atPoint (φ) (productRationalTensor τ.action η.action)
        (SectionFour.diagonalLaurentEvaluation s z) w).trans
          (congrArg (fun q ↦ atPoint q (productRationalTensor τ.action η.action) w)
            (quaternionicResidualOrdinarySharedDiagonalCoordinate_point s m z))
    calc
      _ = F (atPoint p (productRationalTensor τ.action η.action) w) := congrArg F hp
      _ = atPoint p δ.action (F w) := (atPoint_natural p F.toLinearMap F.map_coact w).symm
      _ = atPoint p δ.action v := congrArg (atPoint p δ.action) hw
      _ = (∏ i, (z i : ℂ) ^ lam i) • v := hv.2 z
      _ = (∏ i, (z i : ℂ) ^ lam i) • F w := congrArg (fun u ↦ (∏ i, (z i : ℂ) ^ lam i) • u) hw.symm
      _ = _ := (F.toLinearMap.map_smul _ w).symm
  have hchar' (z : Fin s → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation s z) t w =
        (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) • w := by
    simpa only [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val] using hchar z
  refine ⟨w, hw0, fun j hj ↦ ?_⟩
  simpa only [Int.cast_natCast] using
    quaternionicSharedTensor_character_prefix s m τ.action η.action
      (fun i ↦ (lam i : ℤ)) w hchar' j hj

end ClassicalFPP.SectionFive
