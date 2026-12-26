import ClassicalFPP.SectionFiveQuaternionicOrdinaryResidualTensorWeight

/-! The full inducing character gives all original tensor Cartan equations. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryFullDiagonalCoordinate quaternionicResidualOrdinarySharedDiagonalCoordinate
  quaternionicCompactMatrixAction

variable (s m : ℕ)
local notation "Coord" => ℂ ⊗[ℝ]
  (quaternionicCompactCoordinateAlgebra (s + m) ⊗[ℝ] quaternionicCompactCoordinateAlgebra s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinaryFullDiagonalCoordinate s m
local notation "ψ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance

/-- The actual full inducing character determines the ordinary paired
Cartan weights and annihilation by every positive residual Cartan operator. -/
theorem quaternionicFullSharedTensor_weights_of_inducing_character
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c₁ : RationalRepresentation (quaternionicCompactCoordinateAlgebra (s + m)) U)
    (c₂ : RationalRepresentation (quaternionicCompactCoordinateAlgebra s) V)
    (lam : Weight s) (w : U ⊗[ℂ] V)
    (hchar : ∀ t : Fin (s + m) → ℂˣ,
      atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
        (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom)
        (productRationalTensor c₁ c₂) w =
          (∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i) • w) :
    (∀ i : Fin s,
      TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
        (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
      TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s c₂
        (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
    (∀ j : Fin m,
      TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
        (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w = 0) := by
  let c := productRationalTensor c₁ c₂
  have hsmall (z : Fin s → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation s z)
        (corestrictRationalComodule (ψ).toCoalgHom c) w =
          (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) • w := by
    have hz : atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp
        (r).toAlgHom) c w = (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) • w := by
      simpa only [Fin.append_left, Fin.append_right, Units.val_zpow_eq_zpow_val, zpow_natCast,
        Units.val_pow_eq_pow_val]
        using hchar (Fin.append z (fun _ : Fin m ↦ 1))
    exact (SectionFour.pairCoordinate_corestrict_atPoint (ψ) c
      (SectionFour.diagonalLaurentEvaluation s z) w).trans
        ((congrArg (fun p ↦ atPoint p c w)
          (quaternionicResidualOrdinarySharedDiagonalCoordinate_point s m z)).trans hz)
  let β : Fin (s + m) → ℤ := fun j ↦
    Sum.elim (fun i ↦ (lam i : ℤ)) (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
  have hβ (z : Fin (s + m) → ℂˣ) :
      (∏ j, (((z j) ^ β j : ℂˣ) : ℂ)) =
        ∏ i : Fin s, (z (i.castAdd m) : ℂ) ^ lam i := by
    simp [β, Fin.prod_univ_add]
  have hfull (z : Fin (s + m) → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation (s + m) z)
        (corestrictRationalComodule (φ).toCoalgHom c) w =
          (∏ j, (((z j) ^ β j : ℂˣ) : ℂ)) • w := by
    have hz : atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
        (fun i ↦ z (i.castAdd m)) (fun j ↦ z (j.natAdd s))).comp (r).toAlgHom) c w =
          (∏ j, (((z j) ^ β j : ℂˣ) : ℂ)) • w :=
      (hchar z).trans (congrArg (fun a : ℂ ↦ a • w) (hβ z).symm)
    exact (SectionFour.pairCoordinate_corestrict_atPoint (φ) c
      (SectionFour.diagonalLaurentEvaluation (s + m) z) w).trans
        ((congrArg (fun p ↦ atPoint p c w)
          (quaternionicResidualOrdinaryFullDiagonalCoordinate_point s m z)).trans hz)
  constructor
  · intro i
    simpa only [Int.cast_natCast] using
      quaternionicSharedTensor_character_coordinate s m c₁ c₂
        (fun i ↦ (lam i : ℤ)) w hsmall i
  · intro j
    simpa only [β, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Int.cast_zero, zero_smul] using
      quaternionicFullSharedTensor_character_residual s m c₁ c₂ β w hfull j

end ClassicalFPP.SectionFive
