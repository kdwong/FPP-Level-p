import ClassicalFPP.SectionFiveExchangeAmbientGeometry

/-! The normalized parabolic action on the two exchange planes. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (e : Fin 2 ↪ Fin s)
private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

section NormalizedCoefficient

local notation "d₀" => quaternionicResidualRegularParameters s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d₀
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x
local notation "W" lam:max x:max => pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m d₀
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance

/-- The upper exchange parabolic maps to the actual normalized ordinary
parabolic in arbitrary rank, with its original ambient inclusion. -/
def exchangeAmbientNormalizedParabolicHom
    (horder : Antitone (fun i ↦ d₀ (e i))) :
    exchangeUpperParabolic →ₗ⁅ℂ⁆ (N).parabolicData.parabolic where
  toLinearMap := ((exchangeAmbientLieHom s m e).toLinearMap.comp
    exchangeUpperParabolic.incl.toLinearMap).codRestrict _
      (exchangeAmbientLieHom_upper_mem_parabolic s m e d₀ horder)
  map_lie' {X Y} := Subtype.ext ((exchangeAmbientLieHom s m e).map_lie X.val Y.val)

theorem exchangeAmbientNormalizedParabolicHom_val
    (horder : Antitone (fun i ↦ d₀ (e i))) (X : exchangeUpperParabolic) :
    (exchangeAmbientNormalizedParabolicHom s m e horder X).val =
      exchangeAmbientLieHom s m e X.val := rfl

private theorem exchangeAmbientDiagonal :
    Matrix.diagonal (Sum.elim (fun i ↦ ((![1, -1] : Fin 2 → ℝ) i : ℂ))
      (fun i ↦ ((![1, -1] : Fin 2 → ℝ) i : ℂ))) = exchangeDiagonal := by
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [exchangeDiagonal]

theorem exchangeAmbientNormalizedParabolicHom_split
    (horder : Antitone (fun i ↦ d₀ (e i))) :
    exchangeAmbientNormalizedParabolicHom s m e horder exchangeUpperSplit =
      quaternionicResidualOrdinarySplitParabolicElement s m
        (exchangeAmbientSplitParameters s e ![1, -1]) := by
  apply Subtype.ext
  simpa only [exchangeAmbientNormalizedParabolicHom_val, exchangeUpperSplit, exchangeAmbientDiagonal,
    quaternionicResidualOrdinarySplitParabolicElement_val] using
      exchangeAmbientLieHom_split s m e ![1, -1]

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- The normalized exchange action is the restriction of the actual
inducing coefficient, including its original half-density and character. -/
def exchangeAmbientNormalizedInducingAction
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :
    exchangeUpperParabolic →ₗ⁅ℂ⁆ Module.End ℂ (Z lam).V :=
  (W lam x).action.comp (exchangeAmbientNormalizedParabolicHom s m e horder)

section NormalizedFibreScalar

/-- Every adjacent pair in the ascending original flag has the same
normalized exchange scalar; all other inducing lines remain present. -/
theorem exchangeAmbientNormalizedInducingAction_adjacent_split
    (horder : Antitone (fun i ↦ d₀ (e i)))
    (hadj : (e 0).val = (e 1).val + 1) (lam : Weight s) (x : Fin s → ℝ) (z : (Z lam).V) :
    exchangeAmbientNormalizedInducingAction s m e horder lam x exchangeUpperSplit z =
      (2 * ((x (e 0) : ℂ) - (x (e 1) : ℂ) + 2)) • z := by
  have ht : exchangeAmbientSplitParameters s e ![1, -1] =
      Pi.single (e 0) (1 : ℝ) - Pi.single (e 1) (1 : ℝ) := by
    simp [exchangeAmbientSplitParameters, Fin.sum_univ_two, Pi.single_neg, sub_eq_add_neg]
  have hs : (W lam x).action
      (quaternionicResidualOrdinarySplitParabolicElement s m
        (exchangeAmbientSplitParameters s e ![1, -1])) z =
        (2 * ((x (e 0) : ℂ) - (x (e 1) : ℂ) + 2)) • z := by
    simpa only [ht] using
      quaternionicResidualOrdinaryNormalizedFibre_adjacent_split s m lam x (e 1) (e 0) hadj z
  exact (congrArg (fun Y : (N).parabolicData.parabolic ↦ (W lam x).action Y z)
    (exchangeAmbientNormalizedParabolicHom_split s m e horder)).trans hs

end NormalizedFibreScalar

/-- The entire upper exchange radical annihilates the same original
normalized coefficient in arbitrary rank. -/
theorem exchangeAmbientNormalizedInducingAction_nil
    (horder : StrictAnti (fun i ↦ d₀ (e i)))
    (lam : Weight s) (x : Fin s → ℝ) (Y : exchangeUpperNilradical) (z : (Z lam).V) :
    exchangeAmbientNormalizedInducingAction s m e horder.antitone lam x
      (LieSubalgebra.inclusion exchangeUpperNilradical_le Y) z = 0 := by
  exact quaternionicResidualOrdinaryNormalizedFibre_radical_zero s m d₀ (Z lam) (χ lam x)
    (exchangeAmbientNormalizedParabolicHom s m e horder.antitone
      (LieSubalgebra.inclusion exchangeUpperNilradical_le Y))
    (exchangeAmbientLieHom_nil_mem_radical s m e d₀ horder Y) z

end NormalizedCoefficient

end ClassicalFPP.SectionFive
