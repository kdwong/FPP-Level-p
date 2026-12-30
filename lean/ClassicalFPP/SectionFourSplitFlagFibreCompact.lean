import ClassicalFPP.SectionFourSplitFlagFibreAction
import ClassicalFPP.SectionFourOriginalCompactSchemeInclusion
import ClassicalFPP.SectionFourLemma47FactorCompactAction
import ClassicalFPP.SectionFourTrivialCompactRealPoint
import ClassicalFPP.SectionFourPlaneRationalRealAction

/-! Evaluation of the inducing factors on the actual compact intersection. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "realToComplex" => Complex.ofRealHom

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "P" => (S.parabolic : Grp (Over Base))
local notation "C" => lemma47SplitCompactCoordinate c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c

/-- An orthogonal point of the real parabolic belongs to the rational
compact split stabilizer with the same defining matrix. -/
theorem SplitFlagSmoothScheme.exists_realCompactPoint_of_orthogonal
    (x : pt ⟶ (P).X)
    (hx : (S.parabolicRealEquiv x).val.val.transpose * (S.parabolicRealEquiv x).val.val = 1) :
    ∃ p : C →ₐ[ℝ] ℝ, (lemma47SplitCompactPointsEquiv c (complexPoint C p)).val =
      (S.parabolicRealEquiv x).val.val.map realToComplex := by
  let g := S.parabolicRealEquiv x
  let X := g.val.val
  have hm : X * (g⁻¹).val.val = 1 :=
    congrArg (fun r : symplecticSplitFlagParabolic c ↦ r.val.val) (mul_inv_cancel g)
  have hi : (g⁻¹).val.val = X.transpose := by
    calc
      _ = (X.transpose * X) * (g⁻¹).val.val := by rw [hx, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hm, Matrix.mul_one]
  have hc : Commute X (Matrix.diagonal w) := by
    apply (commute_realDiagonal_iff_support w X).mpr
    intro u v h
    rcases lt_or_gt_of_ne h with h | h
    · exact g.property (i := u) (j := v) (neg_lt_neg h)
    · have hh := (g⁻¹).property (i := v) (j := u) (neg_lt_neg h)
      change (g⁻¹).val.val v u = 0 at hh
      rw [hi] at hh
      exact hh
  have hS : X.map realToComplex ∈ Matrix.symplecticGroup (Fin n) ℂ :=
    SymplecticGroup.map_mem g.val.property realToComplex
  have hO : (X.map realToComplex).transpose * X.map realToComplex = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hx, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC : Commute (X.map realToComplex)
      ((symplecticComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val.map (algebraMap ℂ ℂ)) := by
    rw [lemma47ComplexSplitElement_matrix]
    change Commute (X.map realToComplex)
      ((Matrix.diagonal (fun i ↦ realToComplex (w i))).map (algebraMap ℂ ℂ))
    have hD : (Matrix.diagonal (fun i ↦ realToComplex (w i))).map (algebraMap ℂ ℂ) =
        (Matrix.diagonal w).map realToComplex := by
      simp only [Matrix.diagonal_map (map_zero realToComplex), Algebra.algebraMap_self]
      rfl
    rw [hD]
    exact hc.map ((realToComplex).mapMatrix)
  let Y : lemma47SplitCompactMatrixPoints c ℂ := ⟨_, hS, hO, hC⟩
  let p := (lemma47SplitCompactPointsEquiv c).symm Y
  have hp : (lemma47SplitCompactPointsEquiv c p).val = X.map realToComplex :=
    congrArg Subtype.val ((lemma47SplitCompactPointsEquiv c).apply_symm_apply Y)
  obtain ⟨q, hq⟩ := lemma47SplitCompactPoint_of_real_matrix c p X hp
  exact ⟨q, by rw [hq]; exact hp⟩


section Residual

variable {m : ℕ} {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (f : Z ≃ Fin m) (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "axis" => lemma47SplitAxis I e d
local notation "zeroFibre" => (Equiv.sumCongr f f).symm.trans (lemma47ZeroSplitFibreEquiv I e d hd)
local notation "P′" => (T.parabolic : Grp (Over Base))
local notation "K₀" => originalSymplecticCompactScheme m
local notation "A₀" => compactSymplecticCoordinateAlgebra m
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate axis

/-- The rational compact projection to the residual symplectic factor
evaluates at the actual compact projection of the same real point. -/
theorem lemma47SplitResidualCoordinate_realPoint
    (x : pt ⟶ (P′).X) (p : B →ₐ[ℂ] ℂ)
    (hp : (lemma47SplitCompactPointsEquiv axis p).val =
      (T.parabolicRealEquiv x).val.val.map realToComplex) :
    ∃ k : pt ⟶ (K₀).X,
      realGroupHom (originalSymplecticCompactInclusion m) k =
        T.residualRealProjection I e d hd f he x ∧
      p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom =
        (CompactRealPoints.pointHom A₀ k).ofConv := by
  let z := T.residualRealProjection I e d hd f he x
  let M := (symplecticMatrixPointEquiv ℝ ℝ m z).val
  let q := p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom
  have hM : (compactComplexDefiningMatrix m).map q = M.map realToComplex := by
    change (compactComplexDefiningMatrix m).map
      (p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom) =
      (symplecticMatrixPointEquiv ℝ ℝ m (T.residualRealProjection I e d hd f he x)).val.map realToComplex
    rw [lemma47SplitResidualCoordinate_point, lemma47SplitCompactBlockPointsEquiv_residual_matrix
      I e d hd he p, hp, T.residualRealProjection_matrix I e d hd f he, T.fibreRealProjection_matrix]
    apply Matrix.ext
    rintro (u | u) (v | v) <;> rfl
  have hO : M.transpose * M = 1 := by
    have h := congrArg (fun X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ℂ ⊗[ℝ] A₀) ↦ X.map q)
      (compactComplexDefiningMatrix_orthogonal m)
    rw [Matrix.map_mul, Matrix.transpose_map, hM, ← Matrix.transpose_map, ← Matrix.map_mul,
      Matrix.map_one _ (map_zero q) (map_one q), ← Matrix.map_one realToComplex (map_zero _) (map_one _)] at h
    exact Matrix.ext fun u v ↦ Complex.ofReal_injective
      (congrArg (fun X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ ↦ X u v) h)
  obtain ⟨k, hk⟩ := (originalSymplecticCompactInclusion_range_iff m z).mpr hO
  refine ⟨k, hk, compactComplexCoordinate_ext m ?_⟩
  change (compactComplexDefiningMatrix m).map q =
    (compactComplexDefiningMatrix m).map (CompactRealPoints.pointHom A₀ k).ofConv
  rw [hM, ← compactSymplecticDefiningPoints_matrix, compactSymplecticDefiningPoints_realPoint]
  change (symplecticMatrixPointEquiv ℝ ℝ m z).val.map realToComplex =
    (originalRealCompactPointMatrix m k).map realToComplex
  rw [← hk, originalSymplecticCompactInclusion_matrix]

private local instance residualKilling : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp

/-- The compact action on the residual inducing coefficient is the
pullback of the action of the original compact symplectic group. -/
theorem lemma47SplitResidualModule_real_compact_action
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (x : pt ⟶ (P′).X) (p : B →ₐ[ℂ] ℂ)
    (hp : (lemma47SplitCompactPointsEquiv axis p).val =
      (T.parabolicRealEquiv x).val.val.map realToComplex) :
    ∃ k : pt ⟶ (K₀).X,
      realGroupHom (originalSymplecticCompactInclusion m) k =
        T.residualRealProjection I e d hd f he x ∧
      ∀ v : H.V, atPoint p (lemma47SplitResidualModule I e d hd he f H).coaction v =
        atPoint (CompactRealPoints.pointHom A₀ k).ofConv H.coaction v := by
  obtain ⟨k, hk, hq⟩ := lemma47SplitResidualCoordinate_realPoint I e d hd he f T x p hp
  exact ⟨k, hk, fun v ↦ by rw [lemma47SplitResidualModule_atPoint, hq]⟩

end Residual



section Positive

variable {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (j : D) (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "axis" => lemma47SplitAxis I e d
local notation "P′" => (T.parabolic : Grp (Over Base))
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate axis
local notation "fibre" => lemma47PositiveSplitFibreEquiv I e d hd he j

/-- The algebraic compact matrix on a positive eigenspace is the
complexification of the actual real block projection. -/
theorem lemma47SplitPositiveCoefficients_realPoint
    (x : pt ⟶ (P′).X) (p : B →ₐ[ℂ] ℂ)
    (hp : (lemma47SplitCompactPointsEquiv axis p).val =
      (T.parabolicRealEquiv x).val.val.map realToComplex) :
    (lemma47SplitPositiveCoefficients I e d hd he j).map p =
      (T.fibreRealProjection fibre x).val.map realToComplex := by
  rw [lemma47SplitPositiveCoefficients_map, lemma47SplitCompactBlockPointsEquiv_positive_matrix
    I e d hd he p j, hp, T.fibreRealProjection_matrix]
  rfl

/-- A parity line acts by the prescribed power of the actual real
one-dimensional orthogonal block. -/
theorem lemma47SplitLineParity_real_compact_action [Unique (I j)]
    (a : ℕ) (x : pt ⟶ (P′).X) (p : B →ₐ[ℂ] ℂ)
    (hp : (lemma47SplitCompactPointsEquiv axis p).val =
      (T.parabolicRealEquiv x).val.val.map realToComplex) (v : ℂ) :
    let U := pairCharacterTwist (lemma47SplitLineParity I e d hd he j a)
      (Representations.trivialCoefficients (lemma47SplitLeviPair axis) (ModuleCat.of ℂ ℂ))
    atPoint p U.coaction v = ((T.fibreRealProjection fibre x).val default default : ℂ) ^ a • v := by
  intro U
  rw [lemma47SplitLineParity_atPoint]
  have h := lemma47SplitPositiveCoefficients_realPoint I e d hd he j T x p hp
  rw [lemma47SplitPositiveCoefficients_map] at h
  change (((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.2 j).val default default) ^ a • v = _
  rw [h]
  rfl

end Positive


section DiscretePlane

open RealPlane

variable {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (j : D) (f : I j ≃ Fin 2)
  (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "axis" => lemma47SplitAxis I e d
local notation "planeFibre" => f.symm.trans (lemma47PositiveSplitFibreEquiv I e d hd he j)
local notation "P′" => (T.parabolic : Grp (Over Base))
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate axis

/-- On the actual orthogonal points of the split parabolic, the rational
plane coefficient acts through the prescribed real orthogonal factor. -/
theorem lemma47SplitDiscretePlaneModule_real_compact_action
    (k : ℕ) (hk : 0 < k) (x : pt ⟶ (P′).X)
    (p : B →ₐ[ℂ] ℂ)
    (hp : (lemma47SplitCompactPointsEquiv axis p).val =
      (T.parabolicRealEquiv x).val.val.map realToComplex) :
    ∃ g : planeOriginalPlaneCompact, g.val = T.fibreRealProjection planeFibre x ∧
      ∀ v : planeDiscreteCarrier,
        atPoint p (lemma47SplitDiscretePlaneModule I e d hd he j f k hk).coaction v =
          planeDiscreteCompactAction k hk g v := by
  let q := T.fibreRealProjection planeFibre x
  let A := lemma47SplitPositiveCoefficients I e d hd he j
  have hA : Matrix.reindex f f (A.map p) = q.val.map realToComplex := by
    exact congrArg (Matrix.reindex f f)
      (lemma47SplitPositiveCoefficients_realPoint I e d hd he j T x p hp)
  have h₀ : (A.map p).transpose * A.map p = 1 := by
    rw [show A.map p = _ from lemma47SplitPositiveCoefficients_map I e d hd he p j]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he p).property.2 j)
  have ho : ((q.val).transpose * q.val) = 1 := by
    have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ f) h₀
    rw [map_mul, map_one] at h
    change Matrix.reindex f f (A.map p).transpose * Matrix.reindex f f (A.map p) = 1 at h
    rw [← Matrix.transpose_reindex, hA, ← Matrix.transpose_map, ← Matrix.map_mul] at h
    rw [← Matrix.map_one realToComplex (map_zero _) (map_one _)] at h
    exact Matrix.ext fun u v ↦ Complex.ofReal_injective
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M u v) h)
  let g : planeOriginalPlaneCompact :=
    ⟨q, (mem_typeAGeneralLinearOrthogonalSubgroup q).mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mpr ho)⟩
  refine ⟨g, rfl, fun v ↦ ?_⟩
  rw [lemma47SplitDiscretePlaneModule_atPoint I e d hd he j f k hk p]
  let φ := (lemma47SplitPlaneCoordinate I e d hd he j f).toAlgHom
  have h : planeOrthogonalGenericMatrix.map (p.comp φ) =
      planeIsotropicChangeInverse * planeDiscreteCompactMatrix g * planeIsotropicChange := by
    change planeOrthogonalGenericMatrix.map (p.comp
      (lemma47SplitPlaneCoordinate I e d hd he j f).toAlgHom) = _
    rw [lemma47SplitPlaneCoordinate_point I e d hd he j f p, hA]
    rfl
  rw [planeDiscreteRationalModule_coaction k hk]
  exact LinearMap.congr_fun (planeRationalCompact_atPoint_realAction k hk (p.comp φ) g h) v

end DiscretePlane

end ClassicalFPP.SectionFour
