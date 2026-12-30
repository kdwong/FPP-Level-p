import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct
import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveMinusculeIndependentLines
import ClassicalFPP.SymplecticLineInclusion
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientFunctional
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorPrimitive
import ClassicalFPP.SectionFiveQuaternionicOrdinaryUntwistedTensorHom
import ClassicalFPP.SectionFiveQuaternionicPairedLineCoordinate
import ClassicalFPP.SectionFiveExchangeComplementWeightSpace
import ClassicalFPP.SectionFiveExchangeHighestEmbedding
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

noncomputable section

section SectionFiveQuaternionicLocalLineEmbedding
/-! Prescribed line inclusions in the original product and the selected exchange Levi. -/

open LieAlgebra Matrix
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- A prescribed ordinary line is the same original positive coordinate
line, with identity on every other line and on the residual factor. -/
theorem quaternionicOrdinaryCompactPositiveHom_line
    (s m : ℕ) {R : Type*} [CommRing R] (i : Fin s)
    (g : Matrix.symplecticGroup (Fin 1) R) :
    quaternionicOrdinaryCompactPositiveHom s m R (Pi.mulSingle i g, 1) =
      symplecticLineInclusion (Fin (s + m)) R (i.castAdd m) g := by
  have hcross (a : Fin s) (b : Fin m) : a.castAdd m ≠ b.natAdd s := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hcross' (a : Fin s) (b : Fin m) : b.natAdd s ≠ a.castAdd m := (hcross a b).symm
  apply Subtype.ext
  ext (j | j) (k | k)
  all_goals
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  all_goals
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
  all_goals
    simp [quaternionicOrdinaryCompactPositiveHom, symplecticReindex,
      symplecticCoordinateReindex, symplecticDirectSum,
      quaternionicCompactBlockCoordinatesRing, symplecticLineInclusion,
      symplecticLineProduct, symplecticLineProductMatrix,
      Matrix.reindexAlgEquiv, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      symplecticLineIndices, Matrix.blockDiagonal_apply, Pi.mulSingle_apply,
      Matrix.fromBlocks, Matrix.one_apply, hcross, hcross']

universe u

private theorem compactBlockLieHom_line {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    quaternionicCompactBlockLieHom I J (minusculeLineLieHom i X, 0) =
      minusculeLineLieHom (.inl i : I ⊕ J) X := by
  let L := (quaternionicCompactBlockLieHom I J).toLinearMap.comp
    ((minusculeLineLieHom i).toLinearMap.prod (0 :
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        LieAlgebra.Symplectic.sp J ℂ))
  have he : L = (minusculeLineLieHom (.inl i : I ⊕ J)).toLinearMap := by
    apply (TauCeti.slFinTwoBasis ℂ).ext
    intro a
    change quaternionicCompactBlockLieHom I J
        (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ a), 0) =
      minusculeLineLieHom (.inl i : I ⊕ J) (TauCeti.slFinTwoBasis ℂ a)
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases a <;> apply Subtype.ext
    all_goals
      ext ((j | j) | (k | k)) ((l | l) | (n | n))
    all_goals
      simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
        Matrix.reindexAlgEquiv, Matrix.reindex_apply, minusculeLongRoot,
        minusculeNegativeLongRoot, minusculeDiagonal, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
  exact LinearMap.congr_fun he X

private theorem coordinateLieEquiv_line {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    symplecticCoordinateLieEquiv e (minusculeLineLieHom i X) =
      minusculeLineLieHom (e i) X := by
  let L := (symplecticCoordinateLieEquiv e).toLinearMap.comp
    (minusculeLineLieHom i).toLinearMap
  have he : L = (minusculeLineLieHom (e i)).toLinearMap := by
    apply (TauCeti.slFinTwoBasis ℂ).ext
    intro a
    change symplecticCoordinateLieEquiv e (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ a)) =
      minusculeLineLieHom (e i) (TauCeti.slFinTwoBasis ℂ a)
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases a <;> apply Subtype.ext
    all_goals
      rw [symplecticCoordinateLieEquiv_val]
      ext (j | j) (k | k)
    all_goals
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨k, rfl⟩ := e.surjective k
      simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv,
        Matrix.reindex_apply, minusculeLongRoot,
        minusculeNegativeLongRoot, minusculeDiagonal, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply,
        e.injective.eq_iff]
  exact LinearMap.congr_fun he X

/-- The two independent long-root algebras in the selected exchange
Levi are exactly the original coordinate-line algebras. -/
theorem exchangePlaneLeviLieHom_line
    {s : ℕ} (e : Fin 2 ↪ Fin s) (i : Fin 2)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    exchangePlaneLeviLieHom e (minusculeLineLieHom i X, 0) =
      minusculeLineLieHom (e i) X := by
  change symplecticCoordinateLieEquiv (exchangePlaneIndexEquiv e)
    (quaternionicCompactBlockLieHom (Fin 2) (ExchangePlaneComplement e)
      (minusculeLineLieHom i X, 0)) = _
  rw [compactBlockLieHom_line, coordinateLieEquiv_line, exchangePlaneIndexEquiv_left]

end ClassicalFPP.SectionFive
end SectionFiveQuaternionicLocalLineEmbedding

section SectionFiveExchangeCoefficientRestriction
/-! Restriction of the original symmetric coefficient to two prescribed line factors. -/

open LieAlgebra
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
variable {s : ℕ} (lam : Weight s) (e : Fin 2 ↪ Fin s)
local notation "V" => (fun i : Fin s ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
local notation "W" => (⨂[ℂ] i : Fin s, V i)
local notation "W₂" => (⨂[ℂ] i : Fin 2, V (e i))
local notation "Wᶜ" => (⨂[ℂ] j : ExchangePlaneComplement e, V j.val)

private def coefficientPairSplit : W ≃ₗ[ℂ] W₂ ⊗[ℂ] Wᶜ :=
  (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm).trans
    (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm

private def complementaryFirstCoefficient : Wᶜ →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (ExchangePlaneComplement e) ℂ).compLinearMap
      (fun j ↦ quaternionicLineFirstCoefficient (lam j.val)))

/-- Contract the unchanged factors by their prescribed first coefficients.
The chosen two factors retain their original symmetric-power coordinates. -/
def exchangeCoefficientPairProjection : W →ₗ[ℂ] W₂ :=
  (TensorProduct.rid ℂ W₂).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (complementaryFirstCoefficient lam e)).comp
      (coefficientPairSplit lam e).toLinearMap)

theorem exchangeCoefficientPairProjection_tprod (v : ∀ i, V i) :
    exchangeCoefficientPairProjection lam e (PiTensorProduct.tprod ℂ v) =
      (∏ j : ExchangePlaneComplement e, quaternionicLineFirstCoefficient (lam j.val) (v j.val)) •
        PiTensorProduct.tprod ℂ (fun i : Fin 2 ↦ v (e i)) := by
  have hs : coefficientPairSplit lam e (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i : Fin 2 ↦ v (e i)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun j : ExchangePlaneComplement e ↦ v j.val) := by
    change (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
      (PiTensorProduct.reindex ℂ V (exchangePlaneIndexEquiv e).symm
        (PiTensorProduct.tprod ℂ v)) = _
    exact (congrArg
      (PiTensorProduct.tmulEquivDep ℂ (fun j ↦ V (exchangePlaneIndexEquiv e j))).symm
      (PiTensorProduct.reindex_tprod (R := ℂ) (s := V)
        (exchangePlaneIndexEquiv e).symm v)).trans
      (PiTensorProduct.tmulEquivDep_symm_apply ℂ
        (fun j ↦ V (exchangePlaneIndexEquiv e j)) (fun j ↦ v (exchangePlaneIndexEquiv e j)))
  change TensorProduct.rid ℂ W₂
    (TensorProduct.map LinearMap.id (complementaryFirstCoefficient lam e)
      (coefficientPairSplit lam e (PiTensorProduct.tprod ℂ v))) = _
  rw [hs]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, complementaryFirstCoefficient,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, TensorProduct.rid_tmul]

/-- The original highest tensor projects to the actual highest tensor
on the chosen pair, in all symmetric degrees and with empty complement allowed. -/
theorem exchangeCoefficientPairProjection_highest :
    exchangeCoefficientPairProjection lam e (quaternionicResidualCoefficientHighest lam) =
      quaternionicResidualCoefficientHighest (fun i : Fin 2 ↦ lam (e i)) := by
  rw [quaternionicResidualCoefficientHighest, exchangeCoefficientPairProjection_tprod]
  simp only [quaternionicLineFirstCoefficient_highest, Finset.prod_const_one, one_smul]
  rfl

/-- A map carrying a vector to the prescribed highest tensor remains
nonzero after restriction to the selected two coefficient factors. -/
theorem exchangeCoefficientPairProjection_comp_ne_zero
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (F : U →ₗ[ℂ] W) (u : U)
    (hu : F u = quaternionicResidualCoefficientHighest lam) :
    (exchangeCoefficientPairProjection lam e).comp F ≠ 0 := by
  intro hz
  have h := LinearMap.congr_fun hz u
  change exchangeCoefficientPairProjection lam e (F u) = 0 at h
  rw [hu, exchangeCoefficientPairProjection_highest] at h
  exact quaternionicResidualCoefficientHighest_ne_zero (fun i : Fin 2 ↦ lam (e i)) h

/-- Contraction of the complementary factors intertwines every original
independent line action on the selected pair. No action is imposed on the
complementary first-coefficient functional. -/
theorem exchangeCoefficientPairProjection_factor_action
    (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (z : W) :
    exchangeCoefficientPairProjection lam e
        (quaternionicSymmetricTensorFactorLieAction lam (e i) X z) =
      quaternionicSymmetricTensorFactorLieAction (fun j : Fin 2 ↦ lam (e j)) i X
        (exchangeCoefficientPairProjection lam e z) := by
  let P := exchangeCoefficientPairProjection lam e
  have he : P.comp (quaternionicSymmetricTensorFactorLieAction lam (e i) X) =
      (quaternionicSymmetricTensorFactorLieAction (fun j : Fin 2 ↦ lam (e j)) i X).comp P := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V))
    intro v
    let u := quaternionicCompactLineSymmetricLieAction (lam (e i)) X (v (e i))
    have hp : (∏ j : ExchangePlaneComplement e,
        quaternionicLineFirstCoefficient (lam j.val) (Function.update v (e i) u j.val)) =
        ∏ j : ExchangePlaneComplement e,
          quaternionicLineFirstCoefficient (lam j.val) (v j.val) := by
      apply Finset.prod_congr rfl
      intro j _
      have hn : j.val ≠ e i := fun h ↦ j.property ⟨i, h.symm⟩
      rw [Function.update_of_ne hn]
    have hs : (fun j : Fin 2 ↦ Function.update v (e i) u (e j)) =
        Function.update (fun j : Fin 2 ↦ v (e j)) i u := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
      · rw [Function.update_of_ne (e.injective.ne hj), Function.update_of_ne hj]
    change P (quaternionicSymmetricTensorFactorLieAction lam (e i) X (PiTensorProduct.tprod ℂ v)) = _
    simp only [LinearMap.comp_apply, P, quaternionicSymmetricTensorFactorLieAction_tprod,
      exchangeCoefficientPairProjection_tprod, map_smul]
    rw [hp, hs]
  exact LinearMap.congr_fun he z

end ClassicalFPP.SectionFive
end SectionFiveExchangeCoefficientRestriction

section SectionFiveQuaternionicUntwistedLineHom
/-! Rational equivariance of the original normalized Frobenius map on every paired line. -/

open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicLieCentralizerHopfIdeal quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

private local instance coefficientTensorGroup {s : ℕ} (lam : Weight s) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The rational action on one coefficient factor is the literal
independent symplectic line action, with every other factor fixed. -/
theorem quaternionicSymmetricTensorFactor_at_symplectic_point
    {s : ℕ} (lam : Weight s) (i : Fin s)
    (g : Matrix.symplecticGroup (Fin 1) ℂ)
    (w : ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :
    atPoint (quaternionicCompactComplexEval 1 g)
        (quaternionicSymmetricTensorFactorComodule lam i) w =
      PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
        (symplecticLinePairAction
          ((Pi.mulSingle i g : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) j).val) (lam j)) w := by
  have he : atPoint (quaternionicCompactComplexEval 1 g)
        (quaternionicSymmetricTensorFactorComodule lam i) =
      PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
        (symplecticLinePairAction
          ((Pi.mulSingle i g : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) j).val) (lam j)) := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
      (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
    intro v
    rw [quaternionicSymmetricTensorFactorComodule, piTensorFactorComodule_atPoint_tprod,
      PiTensorProduct.map_tprod]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self, Pi.mulSingle_eq_same]
      exact LinearMap.congr_fun (quaternionicCompactLineSymmetric_atPoint (lam i) g) (v i)
    · rw [Function.update_of_ne hji, Pi.mulSingle_eq_of_ne hji]
      let R := quaternionicCompactSymplecticRepresentation 1
        (quaternionicCompactLineSymmetric (lam j))
      have hR : R 1 (v j) = symmetricPowerLinearMap
          (symplecticLinePairAction (1 : Matrix.symplecticGroup (Fin 1) ℂ).val) (lam j) (v j) :=
        (quaternionicCompactSymplecticRepresentation_apply 1
          (quaternionicCompactLineSymmetric (lam j)) 1 (v j)).trans
            (LinearMap.congr_fun (quaternionicCompactLineSymmetric_atPoint (lam j) 1) (v j))
      simpa only [map_one, Module.End.one_apply] using hR
  exact LinearMap.congr_fun he w

variable (s m : ℕ)
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The actual arbitrary original Frobenius map, after the fixed
quarter-turn, is rationally equivariant for every prescribed paired line.
The paired rational source is constructed from the original coordinate
restrictions; no equivariance hypothesis on the normalized map is supplied. -/
theorem quaternionicUntwistedTensorMap_line_colinear
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ (f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V) (i : Fin s),
      let F := quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f
      F.rTensor (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1) ∘ₗ
          (corestrictRationalComodule
            (quaternionicPairedLineCoordinate (s + m) s (i.castAdd m) i).toCoalgHom
            (productRationalTensor τ.action η.action)).coact =
        (quaternionicSymmetricTensorFactorComodule lam i).coact ∘ₗ F := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f i F
  let t := quaternionicPairedLineCoordinate (s + m) s (i.castAdd m) i
  let c := productRationalTensor τ.action η.action
  apply colinear_of_algebraicPoints (quaternionicCompactAlgebraicPointsSeparate 1) F
  intro p w
  let g := quaternionicCompactSymplecticPointEquiv 1 (toConv p)
  have hp : quaternionicCompactComplexEval 1 g = p := by
    have he := (quaternionicCompactSymplecticPointEquiv 1).symm_apply_apply (toConv p)
    rw [quaternionicCompactSymplecticPointEquiv_symm] at he
    exact congrArg WithConv.ofConv he
  rw [← hp]
  have hs := (SectionFour.pairCoordinate_corestrict_atPoint t c
    (quaternionicCompactComplexEval 1 g) w).trans
    ((congrArg (fun p ↦ atPoint p c w)
      (quaternionicPairedLineCoordinate_point (s + m) s (i.castAdd m) i g)).trans
        (quaternionicTensor_at_symplectic_point (s + m) s τ.action η.action
          (symplecticLineInclusion (Fin (s + m)) ℂ (i.castAdd m) g)
          (symplecticLineInclusion (Fin s) ℂ i g) w))
  have hF := quaternionicResidualOrdinaryUntwistedTensorMap_product
    s m τ η δ hprod lam f (Pi.mulSingle i g, 1) w
  change F (TensorProduct.map
      (quaternionicCompactSymplecticRepresentation (s + m) τ.action
        (quaternionicOrdinaryCompactPositiveHom s m ℂ (Pi.mulSingle i g, 1)))
      (quaternionicCompactSymplecticRepresentation s η.action
        (symplecticLineInclusion (Fin s) ℂ i g)) w) = _ at hF
  rw [quaternionicOrdinaryCompactPositiveHom_line] at hF
  exact (congrArg F hs).trans
    (hF.trans (quaternionicSymmetricTensorFactor_at_symplectic_point lam i g (F w)).symm)

/-- The original normalized Frobenius map intertwines the exact paired
long-root differential with the prescribed symmetric coefficient factor. -/
theorem quaternionicUntwistedTensorMap_line_differential
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ (f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V) (i : Fin s)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)),
      let F := quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f
      F (TensorProduct.map
          (quaternionicCompactMatrixAction (s + m) τ.action (minusculeLineLieHom (i.castAdd m) X))
          LinearMap.id w +
        TensorProduct.map LinearMap.id
          (quaternionicCompactMatrixAction s η.action (minusculeLineLieHom i X)) w) =
        quaternionicSymmetricTensorFactorLieAction lam i X (F w) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f i X w F
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
  letI := corestrictRationalComodule
    (quaternionicPairedLineCoordinate (s + m) s (i.castAdd m) i).toCoalgHom
    (productRationalTensor τ.action η.action)
  letI := quaternionicSymmetricTensorFactorComodule lam i
  let Φ : Hom ℂ B ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ))
      (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    { F with map_coact := quaternionicUntwistedTensorMap_line_colinear s m τ η δ hprod lam f i }
  have hn := differential_natural (quaternionicCompactLineTangentHom X) Φ w
  have hs := quaternionicPairedLineTensor_differential (s + m) s (i.castAdd m) i
    τ.action η.action X w
  change quaternionicSymmetricTensorFactorLieAction lam i X (F w) =
    F (coactComponent (tangentFunctional B (quaternionicCompactLineTangentHom X)) w) at hn
  exact (congrArg F hs).symm.trans hn.symm

end ClassicalFPP.SectionFive
end SectionFiveQuaternionicUntwistedLineHom

section SectionFiveExchangeFrobeniusRestriction
/-! The actual Frobenius direction on a selected local constituent. -/

open LieAlgebra LieModule
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
private local instance fibreGroup {s : ℕ} (lam : Weight s) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing (lam : Weight 2) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction lam)
private local instance fibreModule (lam : Weight 2) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction lam)

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
private local instance productTensorRing : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance productTensorModule : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))

attribute [local irreducible] quaternionicSymmetricTensorLieAction
  quaternionicSymmetricTensorFactorLieAction exchangeTensorCompactLieAction exchangeTensorCompactAction

/-- Restrict an original independent-line Frobenius map to an actual
local invariant submodule and contract only the unchanged coefficient
factors. The resulting homomorphism has the original Frobenius direction,
from that submodule to the two prescribed symmetric powers. -/
theorem exchangePlane_exists_independent_frobenius_restriction
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (lam : Weight (q + 1))
    (F : (V ⊗[ℂ] W) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : V ⊗[ℂ] W),
      F (exchangeTensorCompactAction (V := V) (W := W)
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) w) =
          quaternionicSymmetricTensorFactorLieAction lam (f i) X (F w))
    (S : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W)) :
    let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) S).comp
      (exchangePlaneLocalLieEquiv e f).toLieHom
    letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
    letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
    letI : LieRingModule G S := LieRingModule.compLieHom S (exchangeIndependentModuleAction S)
    letI : LieModule ℂ G S := LieModule.compLieHom S (exchangeIndependentModuleAction S)
    ∃ Φ : S →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam (f i)) (ℂ × ℂ)),
      Φ.toLinearMap = ((exchangeCoefficientPairProjection lam f).comp F).comp S.incl.toLinearMap := by
  intro a
  letI : LieRingModule exchangeLie S := LieRingModule.compLieHom S a
  letI : LieModule ℂ exchangeLie S := LieModule.compLieHom S a
  letI : LieRingModule G S := LieRingModule.compLieHom S (exchangeIndependentModuleAction S)
  letI : LieModule ℂ G S := LieModule.compLieHom S (exchangeIndependentModuleAction S)
  let P := exchangeCoefficientPairProjection lam f
  let L := (P.comp F).comp S.incl.toLinearMap
  have hs (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (v : S) :
      ((⁅DirectSum.of (fun _ : Fin 2 ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X, v⁆ : S) :
        V ⊗[ℂ] W) =
      exchangeTensorCompactAction (V := V) (W := W)
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) v.val := by
    change exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
      ((exchangePlaneLocalLieEquiv e f)
        (minusculeIndependentLinesLieHom (DirectSum.of _ i X))).val v.val = _
    rw [minusculeIndependentLinesLieHom_of]
    change exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W)
      (exchangePlanePairedLieHom e f (minusculeLineLieHom i X)) v.val = _
    have he : exchangePlanePairedLieHom e f (minusculeLineLieHom i X) =
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) :=
      Prod.ext (exchangePlaneLeviLieHom_line e i X) (exchangePlaneLeviLieHom_line f i X)
    rw [he]
    exact congrArg (fun T : (g₁ × g₂) →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) ↦
      T (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) v.val)
        (exchangeTensorCompactLieAction_toLinearMap (p := p) (q := q) (V := V) (W := W))
  refine ⟨{ L with map_lie' := ?_ }, rfl⟩
  intro Y v
  change L ⁅Y, v⁆ = ⁅Y, L v⁆
  induction Y using DirectSum.induction_on with
  | zero => simp only [zero_lie, map_zero]
  | add X Y hX hY => simp only [add_lie, map_add, hX, hY]
  | of i X =>
    have ht : ⁅DirectSum.of (fun _ : Fin 2 ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X,
        L v⁆ = quaternionicSymmetricTensorFactorLieAction (fun j : Fin 2 ↦ lam (f j))
          i X (L v) :=
      congrArg (fun T : Module.End ℂ
        (⨂[ℂ] j : Fin 2, Sym[ℂ]^(lam (f j)) (ℂ × ℂ)) ↦ T (L v))
        (quaternionicSymmetricTensorLieAction_of (fun j : Fin 2 ↦ lam (f j)) i X)
    exact ((congrArg (P.comp F) (hs i X v)).trans
      ((congrArg P (hline i X v.val)).trans
        (exchangeCoefficientPairProjection_factor_action lam f i X (F v.val)))).trans ht.symm

end ClassicalFPP.SectionFive
end SectionFiveExchangeFrobeniusRestriction
