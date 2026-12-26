import ClassicalFPP.SectionFiveQuaternionicOrdinaryResidualTensorWeight
import ClassicalFPP.SectionFourReductiveProductWitness

/-! Actual Frobenius quotients supply all ordinary and residual compact Cartan equations. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullDiagonalCoordinate
  quaternionicResidualOrdinarySharedDiagonalCoordinate
  quaternionicCompactMatrixAction
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinaryFullDiagonalCoordinate s m
local notation "ψ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance

set_option maxHeartbeats 900000 in
set_option diagnostics true in
/-- In every original rational factor decomposition, a nonzero Frobenius
map supplies a nonzero vector mapping to the actual highest tensor. Its
ordinary Cartan weights are the prescribed row, and all independent
positive residual Cartan operators annihilate it. -/
theorem quaternionicResidualOrdinaryHom_full_weight_vector
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        f (hprod.choose w) =
          (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).symm
            (quaternionicResidualCoefficientHighest lam) ∧
        (∀ i : Fin s,
          TensorProduct.map (quaternionicCompactMatrixAction (s + m) τ.action
            (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
          TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s η.action
            (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
        (∀ j : Fin m,
          TensorProduct.map (quaternionicCompactMatrixAction (s + m) τ.action
            (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w = 0) := by
  let cRestricted : TauCeti.Comodule ℂ IndCoord (Fin δ.dim → ℂ) :=
    corestrictRationalComodule (r).toCoalgHom δ.action
  let cCoeff : TauCeti.Comodule ℂ IndCoord (Z lam).V := (Z lam).coaction
  intro f hf
  obtain ⟨v, hv, hfv, hvchar⟩ :=
    quaternionicResidualOrdinaryHom_lift_full_highest_character s m δ lam f hf
  let cδ : TauCeti.Comodule ℂ Coord (Fin δ.dim → ℂ) := δ.action
  let c : TauCeti.Comodule ℂ Coord ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :=
    productRationalTensor τ.action η.action
  let F : Hom ℂ Coord ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (Fin δ.dim → ℂ) :=
    hprod.choose
  have hF : Function.Bijective F.toLinearMap := hprod.choose_spec
  have hwExists : ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ),
      F.toLinearMap w = v := hF.2 v
  let w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ) := Classical.choose hwExists
  have hw : F.toLinearMap w = v := Classical.choose_spec hwExists
  have hw0 : w ≠ 0 := by
    intro hz
    exact hv (hw.symm.trans ((congrArg F.toLinearMap hz).trans F.toLinearMap.map_zero))
  have hfw : f.toLinearMap (F.toLinearMap w) =
      (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).symm
        (quaternionicResidualCoefficientHighest lam) :=
    (congrArg f.toLinearMap hw).trans hfv
  have hchar (t : Fin (s + m) → ℂˣ) :
      atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
        (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom) c w =
        (∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i) • w := by
    let p := (quaternionicResidualOrdinaryDiagonalPoint s m
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom
    let a : ℂ := ∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i
    apply hF.1
    change F.toLinearMap (atPoint p c w) = F.toLinearMap (a • w)
    calc
      _ = atPoint p δ.action (F.toLinearMap w) :=
        (atPoint_natural p F.toLinearMap F.map_coact w).symm
      _ = a • F.toLinearMap w := by
        rw [hw]
        exact hvchar t
      _ = _ := (F.toLinearMap.map_smul a w).symm
  have hsmall (z : Fin s → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation s z)
        (corestrictRationalComodule (ψ).toCoalgHom c) w =
          (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) • w := by
    have hz : atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp
        (r).toAlgHom) c w =
          (∏ i, (((z i) ^ (lam i : ℤ) : ℂˣ) : ℂ)) • w := by
      simpa only [Fin.append_left, Fin.append_right, Units.val_zpow_eq_zpow_val,
        zpow_natCast, Units.val_pow_eq_pow_val]
        using hchar (Fin.append z (fun _ : Fin m ↦ 1))
    exact (SectionFour.pairCoordinate_corestrict_atPoint (ψ)
      c (SectionFour.diagonalLaurentEvaluation s z) w).trans
        ((congrArg (fun p ↦ atPoint p c w)
          (quaternionicResidualOrdinarySharedDiagonalCoordinate_point s m z)).trans hz)
  let β : Fin (s + m) → ℤ := fun j ↦
    -- The residual coordinates have weight zero.
    Sum.elim (fun i ↦ (lam i : ℤ)) (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
  have hfull (z : Fin (s + m) → ℂˣ) :
      atPoint (SectionFour.diagonalLaurentEvaluation (s + m) z)
        (corestrictRationalComodule (φ).toCoalgHom c) w =
          (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • w := by
    have hz : atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
        (fun i ↦ z (i.castAdd m)) (fun j ↦ z (j.natAdd s))).comp (r).toAlgHom)
        c w =
          (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • w := by
      simpa [β, Fin.prod_univ_add] using hchar z
    exact (SectionFour.pairCoordinate_corestrict_atPoint (φ)
      c
      (SectionFour.diagonalLaurentEvaluation (s + m) z) w).trans
        ((congrArg (fun p ↦ atPoint p c w)
          (quaternionicResidualOrdinaryFullDiagonalCoordinate_point s m z)).trans hz)
  refine ⟨w, hw0, hfw, ?_, ?_⟩
  · intro i
    simpa only [Int.cast_natCast] using
      quaternionicSharedTensor_character_coordinate s m τ.action η.action
        (fun i ↦ (lam i : ℤ)) w hsmall i
  · intro j
    simpa only [β, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Int.cast_zero, zero_smul] using
      quaternionicFullSharedTensor_character_residual s m τ.action η.action β w hfull j

end ClassicalFPP.SectionFive
