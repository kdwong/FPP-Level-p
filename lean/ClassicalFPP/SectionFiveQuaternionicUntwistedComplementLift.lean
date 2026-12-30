import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift
import ClassicalFPP.SectionFiveExchangeComplementCartan
import ClassicalFPP.SectionFiveQuaternionicMatrixLieAction

/-! The actual highest coefficient lifts to the prescribed complementary Cartan weight. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Every nonzero original Frobenius map has a preimage of the actual
highest coefficient with the exact complementary Cartan weight, for
every chosen pair of ordinary lines and including the empty complement. -/
theorem quaternionicUntwistedTensorMap_lift_complement_weight
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∀ e : Fin 2 ↪ Fin s,
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f w =
          quaternionicResidualCoefficientHighest lam ∧
        TensorProduct.map
            (quaternionicCompactMatrixAction (s + m) τ.action
              (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)))) LinearMap.id w +
          TensorProduct.map LinearMap.id
            (quaternionicCompactMatrixAction s η.action (exchangePlaneComplementTotal e)) w =
          ((∑ j : ExchangePlaneComplement e, lam j.val : ℕ) : ℂ) • w := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f hf e
  obtain ⟨w, hw, hFw, ho, hr⟩ :=
    quaternionicUntwistedTensorMap_lift_full_weights s m τ η δ hprod lam f hf
  let a := (quaternionicCompactMatrixLieHom (s + m) τ.action).toLinearMap
  let b := (quaternionicCompactMatrixLieHom s η.action).toLinearMap
  let L := ((LinearMap.rTensorHom (Fin η.dim → ℂ)).comp a).coprod
    ((LinearMap.lTensorHom (Fin τ.dim → ℂ)).comp b)
  have ho' (i : Fin s) :
      L ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
        (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w := ho i
  have hr' (j : Fin m) :
      L ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0 := by
    change ((LinearMap.rTensorHom (Fin η.dim → ℂ))
      (a (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) +
      (LinearMap.lTensorHom (Fin τ.dim → ℂ)) (b 0)) w = 0
    rw [b.map_zero, map_zero, add_zero]
    exact hr j
  have hc := exchangePlane_complement_weight_of_full_coordinate_weights s m
    L e (fun i ↦ (lam i : ℂ)) w ho' hr'
  refine ⟨w, hw, hFw, ?_⟩
  change L (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
    exchangePlaneComplementTotal e) w = _
  simpa only [Nat.cast_sum] using hc

end ClassicalFPP.SectionFive
