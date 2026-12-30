import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactLineAction
import ClassicalFPP.SectionFiveQuaternionicResidualCoefficient

/-! The prescribed quaternionic compact action on the actual symmetric line coefficients. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct Quaternion

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

/-- The faithful defining matrix of the original compact quaternionic
line gives exactly the prescribed normalized quaternionic action. -/
theorem symplecticLinePairAction_endQuaternionMatrix
    (u : endQuaternionUnitaryGroup 1) (z : ℂ × ℂ) :
    symplecticLinePairAction (endQuaternionMatrix 1 u) z =
      quaternionicLineComplexNormalized (quaternionicCompactLineUnits u) z := by
  let z' : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ z.1) (fun _ ↦ z.2)
  let w := (endQuaternionCoordinates 1).symm z'
  let v := endQuaternionTuple.symm w
  have hv : quaternionComplexCoordinates (quaternionicCompactLineCoordinates v) = z := by
    have h := (endQuaternionCoordinates 1).apply_symm_apply z'
    apply Prod.ext
    · exact congrFun h (.inl 0)
    · exact congrFun h (.inr 0)
  have hmatrix := congrArg
    (fun f : (Fin 1 ⊕ Fin 1) → ℂ ↦ (f (.inl 0), f (.inr 0)))
    (endQuaternionMatrix_mulVec u z')
  change ((endQuaternionMatrix 1 u).mulVec z' (.inl 0),
      (endQuaternionMatrix 1 u).mulVec z' (.inr 0)) =
    quaternionComplexCoordinates (quaternionicCompactLineCoordinates (u.val v)) at hmatrix
  have hm : symplecticLinePairAction (endQuaternionMatrix 1 u) z =
      quaternionComplexCoordinates (quaternionicCompactLineCoordinates (u.val v)) := by
    simpa [z', symplecticLinePairAction, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hmatrix
  have ha := quaternionicCompactLineHom_action (quaternionicCompactLineEquiv.symm u) v
  change quaternionicCompactLineCoordinates ((quaternionicCompactLineEquiv
      (quaternionicCompactLineEquiv.symm u)).val v) =
    (quaternionicCompactLineUnits u : ℍ) * quaternionicCompactLineCoordinates v at ha
  rw [quaternionicCompactLineEquiv.apply_symm_apply] at ha
  have hz : quaternionicCompactLineCoordinates v = quaternionComplexCoordinates.symm z :=
    quaternionComplexCoordinates.injective (hv.trans (quaternionComplexCoordinates.apply_symm_apply z).symm)
  rw [hm]
  change _ = quaternionComplexCoordinates (quaternionicLineNormalizedLeft
    (quaternionicCompactLineUnits u) (quaternionComplexCoordinates.symm z))
  rw [quaternionicLineNormalizedLeft_apply, quaternionicCompactLineUnits_norm,
    inv_one, Complex.ofReal_one, one_smul]
  exact congrArg quaternionComplexCoordinates (ha.trans
    (congrArg (fun q ↦ (quaternionicCompactLineUnits u : ℍ) * q) hz))

private theorem quaternionicLineComplexSymmetricPower_eq_map
    (k : ℕ) (q : ℍˣ) :
    quaternionicLineComplexSymmetricPower k q =
      symmetricPowerLinearMap (quaternionicLineComplexNormalized q) k := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (ℂ × ℂ))
  intro v
  exact ((exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec q v).trans
    (symmetricPowerLinearMap_tprod (quaternionicLineComplexNormalized q) k v).symm

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The prescribed original compact factors define a point of the full
actual ordinary compact inducing group. -/
def quaternionicResidualOrdinaryOriginalCompactEval
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m) : B →ₐ[ℂ] ℂ :=
  quaternionicOrdinaryCompactProductEval s m d
    (fun i ↦ endQuaternionSymplecticHom 1 (g.1 i), endQuaternionSymplecticHom m g.2)

variable (i : Fin s) (k : ℕ)
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i
local notation "Z" => quaternionicResidualOrdinarySymmetricLine s m i k
local notation "C" => quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
private local instance : FiniteDimensional ℂ (U).V :=
  quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)

/-- In the prescribed symmetric coordinates, the actual normalized
coefficient restricts to the original quaternionic compact line coefficient. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atOriginalCompact
    (x : ℝ) (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
    (v : (Z).V) :
    (C) (atPoint (quaternionicResidualOrdinaryOriginalCompactEval s m g)
      (quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).coaction v) =
      quaternionicLineComplexSymmetricPower k (quaternionicCompactLineUnits (g.1 i)) ((C) v) := by
  let p := quaternionicResidualOrdinaryOriginalCompactEval s m g
  have he : (E).conj (atPoint p (U).coaction) =
      quaternionicLineComplexNormalized (quaternionicCompactLineUnits (g.1 i)) := by
    apply LinearMap.ext
    intro z
    have h := quaternionicResidualRegularFibreCoordinates_atProductPoint s m
      (fun j ↦ endQuaternionSymplecticHom 1 (g.1 j), endQuaternionSymplecticHom m g.2)
      i ((E).symm z)
    simpa only [p, quaternionicResidualOrdinaryOriginalCompactEval,
      LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using
      h.trans (symplecticLinePairAction_endQuaternionMatrix (g.1 i) ((E) ((E).symm z)))
  exact (quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atPoint
    s m i k x p v).trans
    ((congrArg (fun f ↦ symmetricPowerLinearMap f k ((C) v)) he).trans
      (congrArg (fun f : Module.End ℂ (Sym[ℂ]^k (ℂ × ℂ)) ↦ f ((C) v))
        (quaternionicLineComplexSymmetricPower_eq_map k (quaternionicCompactLineUnits (g.1 i))).symm))

end ClassicalFPP.SectionFive
