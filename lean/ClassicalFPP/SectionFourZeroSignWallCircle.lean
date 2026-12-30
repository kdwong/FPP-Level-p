import ClassicalFPP.SectionFourZeroSignWallRoots
import ClassicalFPP.SectionFourZeroSignWallCompact
import ClassicalFPP.SectionFourLemma47CompactHopf
import ClassicalFPP.SectionFourLemma47CompactPhase
import ClassicalFPP.SectionFourSignCompactRootWeights
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.RationalPointHomBialgebra

/-! The algebraic compact circle at a two-line or end wall. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (a c : Fin n → ℝ)

local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "D" => lemma47OriginalSplitParabolicLie n a
local notation "Q" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
variable (ha : Function.Injective (w a))

local notation "M" => zeroSignStageNormalizedData c f hf (D) (zeroSignFlag_stable a)

section WallRoot

attribute [local instance] LieRing.ofAssociativeRing

local notation "Idx" => Fin n ⊕ Fin n
local notation "opp" => oppositeSignedSplitAxis
local notation "e" => symplecticComplexification (I := Fin n)

open ZeroSignWallAux

private def wallActiveProjection (p q : Idx) : Matrix Idx Idx ℝ :=
  Matrix.diagonal (fun i ↦ if Sum.elim id id i ∈ zeroSignWallActiveAxes p q then 1 else 0)

private def wallCompactRotationGenerator (p q : Idx) : Matrix Idx Idx ℝ :=
  symplecticMatrixRootVector q p - symplecticMatrixRootVector p q

private theorem wallCompactRotationGenerator_transpose (p q : Idx) :
    (wallCompactRotationGenerator p q).transpose = -wallCompactRotationGenerator p q := by
  simp only [wallCompactRotationGenerator, Matrix.transpose_sub, symplecticMatrixRootVector_transpose,
    neg_sub]

private theorem wall_same_axis {p q : Idx} :
    Sum.elim id id p = Sum.elim id id q ↔ p = q ∨ p = opp q := by
  cases p <;> cases q <;> simp [oppositeSignedSplitAxis]

private theorem wallCompactRotationGenerator_square {p q : Idx} (hne : p ≠ q) :
    wallCompactRotationGenerator p q * wallCompactRotationGenerator p q = -wallActiveProjection p q := by
  classical
  have hsgn : wallPartnerSign q p = wallPartnerSign p q := by simp [wallPartnerSign, eq_comm]
  have hsq : wallPartnerSign p q * wallPartnerSign p q = 1 := by unfold wallPartnerSign; split <;> norm_num
  have hop (k : Idx) : Sum.elim id id (opp k) = Sum.elim id id k := by cases k <;> rfl
  have hone (i : Idx) : i ≠ opp i := by cases i <;> simp [oppositeSignedSplitAxis]
  rw [wallCompactRotationGenerator, wallRoot_matrix hne.symm, wallRoot_matrix hne]
  by_cases h : Sum.elim id id p = Sum.elim id id q
  · have hq : q = opp p := by
      rcases p with i | i <;> rcases q with j | j <;> change i = j at h <;> subst j
      · exact (hne rfl).elim
      · rfl
      · rfl
      · exact (hne rfl).elim
    rw [if_pos h, if_pos h.symm, add_zero, add_zero]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, Matrix.single_mul_single_of_ne _ _ _ _ hne.symm,
      mul_one, zero_sub, sub_zero]
    ext i j
    by_cases he : i = j
    · subst j
      rw [hq]
      by_cases hp : p = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, Matrix.single_apply, (hone p).symm]
      by_cases hp' : opp p = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, hop, Matrix.single_apply, hone p]
      simp [wallActiveProjection, zeroSignWallActiveAxes, hop, wall_same_axis,
        Matrix.single_apply, hp, hp', Ne.symm hp, Ne.symm hp']
    · have hn (k : Idx) : ¬(k = i ∧ k = j) := fun h ↦ he (h.1.symm.trans h.2)
      simp [wallActiveProjection, Matrix.diagonal_apply_ne _ he, Matrix.single_apply, hn]
  · have h₁ : p ≠ opp q := fun he ↦ h ((congrArg (Sum.elim id id) he).trans (hop q))
    have hqp : Sum.elim id id q ≠ Sum.elim id id p := Ne.symm h
    have h₂ : q ≠ opp p := fun he ↦ hqp ((congrArg (Sum.elim id id) he).trans (hop p))
    have h₃ : opp p ≠ opp q := fun he ↦ h ((hop p).symm.trans
      ((congrArg (Sum.elim id id) he).trans (hop q)))
    rw [if_neg h, if_neg hqp, hsgn]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.symm, Matrix.single_mul_single_of_ne _ _ _ _ h₁,
      Matrix.single_mul_single_of_ne _ _ _ _ h₁.symm, Matrix.single_mul_single_of_ne _ _ _ _ h₂,
      Matrix.single_mul_single_of_ne _ _ _ _ h₂.symm, Matrix.single_mul_single_of_ne _ _ _ _ h₃,
      Matrix.single_mul_single_of_ne _ _ _ _ h₃.symm, Matrix.single_mul_single_of_ne _ _ _ _ (hone p),
      Matrix.single_mul_single_of_ne _ _ _ _ (hone p).symm, Matrix.single_mul_single_of_ne _ _ _ _ (hone q),
      Matrix.single_mul_single_of_ne _ _ _ _ (hone q).symm, mul_one, hsq, add_zero, zero_add,
      zero_sub, sub_zero]
    ext i j
    by_cases he : i = j
    · subst j
      by_cases hp : p = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, Matrix.single_apply,
          hne.symm, (hone p).symm, h₁.symm]
      by_cases hq : q = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, Matrix.single_apply,
          hne, (hone q).symm, h₂.symm]
      by_cases hp' : opp p = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, hop, Matrix.single_apply,
          hone p, h₂, h₃.symm]
      by_cases hq' : opp q = i
      · subst i
        simp [wallActiveProjection, zeroSignWallActiveAxes, hop, Matrix.single_apply,
          hone q, h₁, h₃]
      simp [wallActiveProjection, zeroSignWallActiveAxes, wall_same_axis,
        Matrix.single_apply, hp, hq, hp', hq', Ne.symm hp, Ne.symm hq, Ne.symm hp', Ne.symm hq']
    · have hn (k : Idx) : ¬(k = i ∧ k = j) := fun h ↦ he (h.1.symm.trans h.2)
      simp [wallActiveProjection, Matrix.diagonal_apply_ne _ he, Matrix.single_apply, hn]

private theorem wallActiveProjection_squared (p q : Idx) :
    wallActiveProjection p q * wallActiveProjection p q = wallActiveProjection p q := by
  unfold wallActiveProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> norm_num

private theorem wallRoot_projection_left {p q : Idx} (hne : p ≠ q) :
    wallActiveProjection p q * symplecticMatrixRootVector q p = symplecticMatrixRootVector q p := by
  ext i j
  rw [wallActiveProjection, Matrix.diagonal_mul]
  by_cases hi : Sum.elim id id i ∈ zeroSignWallActiveAxes p q
  · simp [hi]
  · have hq : q ≠ i := by
      intro h
      subst i
      exact hi (by simp [zeroSignWallActiveAxes])
    have hp : opp p ≠ i := by
      intro h
      subst i
      apply hi
      cases p <;> simp [oppositeSignedSplitAxis, zeroSignWallActiveAxes]
    rw [if_neg hi, zero_mul, wallRoot_matrix hne.symm]
    split <;> simp [Matrix.single_apply, hq, hp]

private theorem wallProjection_rotation {p q : Idx} (hne : p ≠ q) :
    wallActiveProjection p q * wallCompactRotationGenerator p q = wallCompactRotationGenerator p q ∧
      wallCompactRotationGenerator p q * wallActiveProjection p q = wallCompactRotationGenerator p q := by
  have hsym : wallActiveProjection p q = wallActiveProjection q p := by
    simp [wallActiveProjection, zeroSignWallActiveAxes, Finset.pair_comm]
  have h₁ := wallRoot_projection_left hne
  have h₂ := wallRoot_projection_left hne.symm
  rw [← hsym] at h₂
  have h : wallActiveProjection p q * wallCompactRotationGenerator p q =
      wallCompactRotationGenerator p q := by
    rw [wallCompactRotationGenerator, Matrix.mul_sub, h₁, h₂]
  refine ⟨h, ?_⟩
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, wallCompactRotationGenerator_transpose] at ht
  have hP : (wallActiveProjection p q).transpose = wallActiveProjection p q := Matrix.diagonal_transpose _
  rw [hP, Matrix.neg_mul, neg_inj] at ht
  exact ht

private def wallCircleMatrix (p q : Idx) (z : ℂˣ) : Matrix Idx Idx ℂ :=
  1 + (((z : ℂ) + (↑z⁻¹ : ℂ)) / 2 - 1) • (wallActiveProjection p q).map (algebraMap ℝ ℂ) +
    (((z : ℂ) - (↑z⁻¹ : ℂ)) / 2) • ((-Complex.I) • (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ))

private theorem wallCircleMatrix_products {p q : Idx} (hne : p ≠ q) :
    let P₁ := (wallActiveProjection p q).map (algebraMap ℝ ℂ)
    let H := (-Complex.I) • (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)
    P₁ * P₁ = P₁ ∧ H * H = P₁ ∧ P₁ * H = H ∧ H * P₁ = H := by
  intro P₁ H
  let rotation := (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)
  have hPP : P₁ * P₁ = P₁ := by
    rw [← Matrix.map_mul]
    exact congrArg (fun matrix : Matrix Idx Idx ℝ ↦ matrix.map (algebraMap ℝ ℂ))
      (wallActiveProjection_squared p q)
  have hHH : H * H = P₁ := by
    have hKK : rotation * rotation = -P₁ := by
      rw [← Matrix.map_mul, wallCompactRotationGenerator_square hne,
        Matrix.map_neg (algebraMap ℝ ℂ) (map_neg (algebraMap ℝ ℂ))]
    rw [show H = (-Complex.I) • rotation from rfl, Matrix.smul_mul, Matrix.mul_smul, hKK,
      smul_smul, smul_neg]
    simp [Complex.I_sq]
  have hPH : P₁ * H = H ∧ H * P₁ = H := by
    have hPK := wallProjection_rotation hne
    constructor
    · rw [show H = (-Complex.I) • rotation from rfl, Matrix.mul_smul, ← Matrix.map_mul, hPK.1]
    · rw [show H = (-Complex.I) • rotation from rfl, Matrix.smul_mul, ← Matrix.map_mul, hPK.2]
  exact ⟨hPP, hHH, hPH.1, hPH.2⟩

private theorem wallCircleMatrix_forms {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) (z : ℂˣ) :
    wallCircleMatrix p q z ∈ Matrix.symplecticGroup (Fin n) ℂ ∧
      (wallCircleMatrix p q z).transpose * wallCircleMatrix p q z = 1 ∧
      Commute (wallCircleMatrix p q z)
        ((e ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val.map (algebraMap ℂ ℂ)) := by
  let P₁ := (wallActiveProjection p q).map (algebraMap ℝ ℂ)
  let rotation := (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)
  let H := (-Complex.I) • rotation
  let aCoeff := ((z : ℂ) + (↑z⁻¹ : ℂ)) / 2 - 1
  let bCoeff := ((z : ℂ) - (↑z⁻¹ : ℂ)) / 2
  let W := wallCircleMatrix p q z
  obtain ⟨hPP, hHH, hPH, hHP⟩ := wallCircleMatrix_products hne
  change P₁ * P₁ = P₁ at hPP
  change H * H = P₁ at hHH
  change P₁ * H = H at hPH
  change H * P₁ = H at hHP
  have hPt : P₁.transpose = P₁ := by
    rw [← Matrix.transpose_map]
    exact congrArg (fun matrix : Matrix Idx Idx ℝ ↦ matrix.map (algebraMap ℝ ℂ)) (Matrix.diagonal_transpose _)
  have hHt : H.transpose = -H := by
    rw [show H = (-Complex.I) • rotation from rfl, Matrix.transpose_smul, ← Matrix.transpose_map,
      wallCompactRotationGenerator_transpose,
      Matrix.map_neg (algebraMap ℝ ℂ) (map_neg (algebraMap ℝ ℂ)), smul_neg]
  have hW : W.transpose * W = 1 := by
    change (1 + aCoeff • P₁ + bCoeff • H).transpose * (1 + aCoeff • P₁ + bCoeff • H) = 1
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_smul, hPt, hHt, smul_neg]
    have hz : (z : ℂ) * (↑z⁻¹ : ℂ) = 1 := congrArg Units.val (mul_inv_cancel z)
    have hcoef : aCoeff + aCoeff + aCoeff * aCoeff - bCoeff * bCoeff = 0 := by
      dsimp only [aCoeff, bCoeff]
      linear_combination hz
    calc
      _ = 1 + (aCoeff + aCoeff + aCoeff * aCoeff - bCoeff * bCoeff) • P₁ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
          hPP, hPH, hHP, hHH]
        module
      _ = 1 := by rw [hcoef, zero_smul, add_zero]
  have hL : (e ((zeroSignFlagWallLeviRoot c hc).val -
      (zeroSignFlagWallLeviRoot c hc.symm).val)).val = rotation := by
    rw [map_sub]
    ext i j
    change (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val i j -
      (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q)).val i j = _
    rw [wallRoot_complex_entry, wallRoot_complex_entry]
    exact (Complex.ofReal_sub _ _).symm
  let splitElement := (e ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val
  have hKD : Commute rotation splitElement := by
    change Commute rotation (e ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val
    rw [← hL, lemma47ComplexSplitElement_matrix]
    exact (lemma47SplitLeviMatrixLie_iff_commute c _).mp
      ((zeroSignFlagWallLeviRoot c hc - zeroSignFlagWallLeviRoot c hc.symm).property)
  have hKJ : Commute rotation (Matrix.J (Fin n) ℂ) := by
    have hK := (e ((zeroSignFlagWallLeviRoot c hc).val -
      (zeroSignFlagWallLeviRoot c hc.symm).val)).property
    change (e ((zeroSignFlagWallLeviRoot c hc).val - (zeroSignFlagWallLeviRoot c hc.symm).val)).val ∈
      skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ) at hK
    rw [mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, hL] at hK
    change rotation.transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * (-rotation) at hK
    have ht : rotation.transpose = -rotation := by
      rw [← Matrix.transpose_map, wallCompactRotationGenerator_transpose,
        Matrix.map_neg (algebraMap ℝ ℂ) (map_neg (algebraMap ℝ ℂ))]
    rw [ht, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at hK
    exact hK
  have hWD {D' : Matrix Idx Idx ℂ} (hK : Commute rotation D') : Commute W D' := by
    have hH := hK.smul_left (-Complex.I)
    have hP : Commute P₁ D' := hHH ▸ hH.mul_left hH
    exact ((Commute.one_left D').add_left (hP.smul_left aCoeff)).add_left (hH.smul_left bCoeff)
  refine ⟨SymplecticGroup.mem_iff'.mpr ?_, hW, ?_⟩
  · have hj := (hWD hKJ).eq
    rw [Matrix.mul_assoc, ← hj, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  · change Commute W (splitElement.map (algebraMap ℂ ℂ))
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using hWD hKD

/-- The active circle lies in the actual compact algebraic wall
stabilizer, in the coordinates of the original symplectic group. -/
def zeroSignWallCirclePoint {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) (z : ℂˣ) : C →ₐ[ℂ] ℂ :=
  (lemma47SplitCompactPointsEquiv c).symm ⟨wallCircleMatrix p q z, wallCircleMatrix_forms c hc hne z⟩

private theorem wallCircleMatrix_mul {p q : Idx} (hne : p ≠ q) (z t : ℂˣ) :
    wallCircleMatrix p q (z * t) = wallCircleMatrix p q z * wallCircleMatrix p q t := by
  let P₁ := (wallActiveProjection p q).map (algebraMap ℝ ℂ)
  let H := (-Complex.I) • (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)
  let aCoeff (x : ℂˣ) := ((x : ℂ) + (↑x⁻¹ : ℂ)) / 2 - 1
  let bCoeff (x : ℂˣ) := ((x : ℂ) - (↑x⁻¹ : ℂ)) / 2
  have hA : aCoeff (z * t) = aCoeff z + aCoeff t + aCoeff z * aCoeff t + bCoeff z * bCoeff t := by
    dsimp only [aCoeff, bCoeff]
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    ring
  have hB : bCoeff (z * t) = bCoeff z + bCoeff t + aCoeff z * bCoeff t + bCoeff z * aCoeff t := by
    dsimp only [aCoeff, bCoeff]
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    ring
  obtain ⟨hPP, hHH, hPH, hHP⟩ := wallCircleMatrix_products hne
  change P₁ * P₁ = P₁ at hPP
  change H * H = P₁ at hHH
  change P₁ * H = H at hPH
  change H * P₁ = H at hHP
  change 1 + aCoeff (z * t) • P₁ + bCoeff (z * t) • H =
    (1 + aCoeff z • P₁ + bCoeff z • H) * (1 + aCoeff t • P₁ + bCoeff t • H)
  rw [hA, hB]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hPP, hPH, hHP, hHH]
  module

private theorem wallCompactPoint_mul_matrix (x y : WithConv (C →ₐ[ℂ] ℂ)) :
    (lemma47SplitCompactPointsEquiv c (x * y).ofConv).val =
      (lemma47SplitCompactPointsEquiv c x.ofConv).val * (lemma47SplitCompactPointsEquiv c y.ofConv).val := by
  let g := (compactSymplecticDefiningPoints n).comp (BialgHom.mapDomain r)
  have hg (u : WithConv (C →ₐ[ℂ] ℂ)) : (g u).val.val =
      (lemma47SplitCompactPointsEquiv c u.ofConv).val := by
    rw [lemma47SplitCompactPointsEquiv_matrix, ← lemma47SplitCompactComplexGenericMatrix_restriction,
      Matrix.map_map]
    exact compactSymplecticDefiningPoints_matrix n _
  rw [← hg, ← hg, ← hg, map_mul]
  rfl

/-- The algebraic rank-one circle in the full original compact wall group. -/
def zeroSignWallCircleHom {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    ℂˣ →* WithConv (C →ₐ[ℂ] ℂ) where
  toFun z := WithConv.toConv (zeroSignWallCirclePoint c hc hne z)
  map_one' := by
    apply WithConv.ofConv_injective
    apply (lemma47SplitCompactPointsEquiv c).injective
    apply Subtype.ext
    rw [zeroSignWallCirclePoint, Equiv.apply_symm_apply, lemma47SplitCompactPointsEquiv_matrix]
    change wallCircleMatrix p q 1 =
      (lemma47SplitCompactDefiningMatrix c).map (Bialgebra.counitAlgHom ℂ C)
    rw [lemma47SplitCompactDefiningMatrix_counit]
    norm_num [wallCircleMatrix]
  map_mul' z t := by
    apply WithConv.ofConv_injective
    apply (lemma47SplitCompactPointsEquiv c).injective
    apply Subtype.ext
    rw [wallCompactPoint_mul_matrix]
    simp only [zeroSignWallCirclePoint, Equiv.apply_symm_apply]
    exact wallCircleMatrix_mul hne z t

local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)
local notation "ev₁" => fun z : ℂˣ ↦ diagonalLaurentEvaluation 1 (fun _ ↦ z)

private def wallLaurentUnit : L₁ˣ :=
  (AddMonoidAlgebra.of ℂ (Fin 1 → ℤ)).toHomUnits (Multiplicative.ofAdd (fun _ ↦ 1))

private theorem wallLaurentUnit_zpow (k : ℤ) :
    (((wallLaurentUnit ^ k : L₁ˣ) : L₁)) = diagonalLaurentMonomial (fun _ : Fin 1 ↦ k) := by
  rw [wallLaurentUnit, ← map_zpow]
  change AddMonoidAlgebra.of ℂ _ ((Multiplicative.ofAdd (fun _ : Fin 1 ↦ (1 : ℤ))) ^ k) =
    AddMonoidAlgebra.of ℂ _ (Multiplicative.ofAdd (fun _ : Fin 1 ↦ k))
  apply congrArg (AddMonoidAlgebra.of ℂ (Fin 1 → ℤ))
  change Multiplicative.ofAdd ((k : ℤ) • (fun _ : Fin 1 ↦ (1 : ℤ))) = _
  apply congrArg Multiplicative.ofAdd
  funext i
  simp

private def wallLaurentPointUnit : WithConv (L₁ →ₐ[ℂ] ℂ) →* ℂˣ where
  toFun t := Units.map t.ofConv.toMonoidHom wallLaurentUnit
  map_one' := by
    apply Units.ext
    change Coalgebra.counit (R := ℂ) (↑wallLaurentUnit : L₁) = 1
    rw [← zpow_one wallLaurentUnit, wallLaurentUnit_zpow]
    exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) («A» := ℂ) _).counit_eq_one
  map_mul' t u := by
    apply Units.ext
    change (t * u).ofConv (↑wallLaurentUnit : L₁) =
      t.ofConv (↑wallLaurentUnit : L₁) * u.ofConv (↑wallLaurentUnit : L₁)
    rw [← zpow_one wallLaurentUnit, wallLaurentUnit_zpow, AlgHom.convMul_apply,
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) («A» := ℂ) _).comul_eq_tmul_self]
    rfl

private theorem wallLaurentPointUnit_evaluation (t : WithConv (L₁ →ₐ[ℂ] ℂ)) :
    t.ofConv = ev₁ (wallLaurentPointUnit t) := by
  apply (AddMonoidAlgebra.lift ℂ ℂ (Fin 1 → ℤ)).symm.injective
  apply MonoidHom.ext
  intro m
  let β := m.toAdd
  change t.ofConv (diagonalLaurentMonomial β) =
    ev₁ (wallLaurentPointUnit t) (diagonalLaurentMonomial β)
  have hβ : β = fun _ ↦ β 0 := funext fun i ↦ congrArg β (Subsingleton.elim i 0)
  rw [diagonalLaurentEvaluation_monomial, Fin.prod_univ_one, hβ, ← wallLaurentUnit_zpow]
  exact congrArg Units.val (map_zpow (Units.map t.ofConv.toMonoidHom) wallLaurentUnit (β 0))

private def wallCircleLaurentMatrix (p q : Idx) : Matrix Idx Idx L₁ :=
  let z := (wallLaurentUnit : L₁)
  let z' := (↑wallLaurentUnit⁻¹ : L₁)
  let i := algebraMap ℂ L₁
  1 + ((z + z') * i (1 / 2) - 1) • ((wallActiveProjection p q).map (i.comp (algebraMap ℝ ℂ))) +
    ((z - z') * i (1 / 2)) • (((-Complex.I) •
      (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)).map i)

private theorem wallCircleLaurentMatrix_eval (p q : Idx) (z : ℂˣ) :
    (wallCircleLaurentMatrix p q).map (ev₁ z) = wallCircleMatrix p q z := by
  have hz : ev₁ z (↑wallLaurentUnit : L₁) = (z : ℂ) := by
    rw [← zpow_one wallLaurentUnit, wallLaurentUnit_zpow, diagonalLaurentEvaluation_monomial,
      Fin.prod_univ_one, zpow_one]
  have hz' : ev₁ z (↑wallLaurentUnit⁻¹ : L₁) = (↑z⁻¹ : ℂ) := by
    rw [← zpow_neg_one wallLaurentUnit, wallLaurentUnit_zpow, diagonalLaurentEvaluation_monomial,
      Fin.prod_univ_one, zpow_neg_one]
  ext i j
  have hOne : ev₁ z ((1 : Matrix Idx Idx L₁) i j) = (1 : Matrix Idx Idx ℂ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp only [wallCircleLaurentMatrix, wallCircleMatrix, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, RingHom.comp_apply, map_add, map_sub, map_mul, map_one, hOne, hz, hz',
    AlgHom.commutes, Algebra.algebraMap_self_apply, smul_eq_mul, div_eq_mul_inv, one_mul]

private theorem wallLaurentMatrix_ext {X Y : Matrix Idx Idx L₁}
    (h : ∀ z : ℂˣ, X.map (ev₁ z) = Y.map (ev₁ z)) : X = Y := by
  apply Matrix.ext
  intro i j
  apply diagonalLaurentEvaluation_separating 1
  intro z
  have hz : z = fun _ ↦ z 0 := funext fun a ↦ congrArg z (Subsingleton.elim a 0)
  rw [hz]
  exact congrArg (fun W : Matrix Idx Idx ℂ ↦ W i j) (h (z 0))

private def wallCircleCoordinateAlgHom {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) : C →ₐ[ℂ] L₁ := by
  let W := wallCircleLaurentMatrix p q
  refine (lemma47SplitCompactPointsEquiv c).symm ⟨W, ?_, ?_, ?_⟩
  · apply SymplecticGroup.mem_iff'.mpr
    apply wallLaurentMatrix_ext
    intro z
    simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J, W, wallCircleLaurentMatrix_eval]
    exact SymplecticGroup.mem_iff'.mp (wallCircleMatrix_forms c hc hne z).1
  · apply wallLaurentMatrix_ext
    intro z
    rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [show W.map (ev₁ z) = wallCircleMatrix p q z from wallCircleLaurentMatrix_eval p q z]
    exact (wallCircleMatrix_forms c hc hne z).2.1
  · apply wallLaurentMatrix_ext
    intro z
    have hbase : (ev₁ z : L₁ →ₐ[ℂ] ℂ) ∘ algebraMap ℂ L₁ = ⇑(algebraMap ℂ ℂ) :=
      funext (fun u ↦ (ev₁ z).commutes u)
    simp only [Matrix.map_mul, Matrix.map_map, W, wallCircleLaurentMatrix_eval, hbase]
    exact (wallCircleMatrix_forms c hc hne z).2.2.eq

private theorem wallCircleCoordinateAlgHom_evaluation {p q : Idx} (hc : w c p = w c q)
    (hne : p ≠ q) (z : ℂˣ) :
    (ev₁ z).comp (wallCircleCoordinateAlgHom c hc hne) = zeroSignWallCirclePoint c hc hne z := by
  apply (lemma47SplitCompactPointsEquiv c).injective
  apply Subtype.ext
  rw [lemma47SplitCompactPointsEquiv_matrix, zeroSignWallCirclePoint, Equiv.apply_symm_apply]
  change ((lemma47SplitCompactDefiningMatrix c).map
    (wallCircleCoordinateAlgHom c hc hne)).map (ev₁ z) = _
  rw [lemma47SplitCompactDefiningMatrix_point, wallCircleCoordinateAlgHom, Equiv.apply_symm_apply]
  exact wallCircleLaurentMatrix_eval p q z

/-- The Laurent coordinate morphism of the actual compact circle in a wall Levi. -/
def zeroSignWallCircleCoordinate {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) : C →ₐc[ℂ] L₁ :=
  bialgHomOfPointHom
    (fun x y h ↦ diagonalLaurentEvaluation_separating 1 x y (fun z ↦ h (diagonalLaurentEvaluation 1 z)))
    (wallCircleCoordinateAlgHom c hc hne) ((zeroSignWallCircleHom c hc hne).comp wallLaurentPointUnit)
    (fun t ↦ by
      change zeroSignWallCirclePoint c hc hne (wallLaurentPointUnit t) =
        t.ofConv.comp (wallCircleCoordinateAlgHom c hc hne)
      rw [wallLaurentPointUnit_evaluation t, wallCircleCoordinateAlgHom_evaluation])

theorem zeroSignWallCircleCoordinate_evaluation {p q : Idx} (hc : w c p = w c q)
    (hne : p ≠ q) (z : ℂˣ) :
    (ev₁ z).comp (zeroSignWallCircleCoordinate c hc hne).toAlgHom = zeroSignWallCirclePoint c hc hne z :=
  wallCircleCoordinateAlgHom_evaluation c hc hne z

private theorem wallTangent_map {R S I : Type}
    [CommRing R] [HopfAlgebra ℂ R] [CommRing S] [HopfAlgebra ℂ S]
    (φ : R →ₐc[ℂ] S) (t : AlgebraicGroupLieAlgebra ℂ S)
    (V : Matrix I I R) :
    V.map (tangentFunctional R (coordinateTangentMap φ t)) =
      (V.map φ.toAlgHom).map (tangentFunctional S t) := by
  rw [coordinateTangentMap_functional]
  rfl

private theorem wallCompact_derivative
    (t : AlgebraicGroupLieAlgebra ℂ C) :
    compactDefiningMatrixLieHom n (coordinateTangentMap r t) =
      (lemma47SplitCompactDefiningMatrix c).map (tangentFunctional C t) := by
  have hcoeff := compactSymplecticDefiningRepresentation_coefficients n
  have hrest := lemma47SplitCompactComplexGenericMatrix_restriction c
  refine (compactDefiningMatrixLieHom_apply n _).trans ?_
  exact (congrArg (fun V : Matrix Idx Idx A ↦ V.map (tangentFunctional A
    (coordinateTangentMap r t))) hcoeff).trans
    ((wallTangent_map r t (compactComplexDefiningMatrix n)).trans
      (congrArg (fun V : Matrix Idx Idx C ↦ V.map (tangentFunctional C t)) hrest))

set_option maxHeartbeats 450000 in
/-- The derivative at the identity of the Laurent circle is the
compact Cartan generator of the same wall's embedded `sl₂`. -/
theorem zeroSignWallCircleCoordinate_tangent {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    (Q).inclusion (coordinateTangentMap (zeroSignWallCircleCoordinate c hc hne)
      (diagonalLaurentTangent (0 : Fin 1))) =
      zeroSignFlagWallRankOneLieHom c hc hne RealPlane.planeH := by
  let φ := zeroSignWallCircleCoordinate c hc hne
  let tangent := diagonalLaurentTangent (0 : Fin 1)
  let d := diagonalLaurentExponent (0 : Fin 1)
  have hW : (lemma47SplitCompactDefiningMatrix c).map φ = wallCircleLaurentMatrix p q := by
    change (lemma47SplitCompactDefiningMatrix c).map (wallCircleCoordinateAlgHom c hc hne) = _
    rw [lemma47SplitCompactDefiningMatrix_point, wallCircleCoordinateAlgHom, Equiv.apply_symm_apply]
  have hM : (wallCircleLaurentMatrix p q).map d =
      (-Complex.I) • (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ) := by
    let z := (wallLaurentUnit : L₁)
    let z' := (↑wallLaurentUnit⁻¹ : L₁)
    have hz : d z = 1 := by
      change d (↑wallLaurentUnit : L₁) = 1
      rw [← zpow_one wallLaurentUnit, wallLaurentUnit_zpow]
      simp [d]
    have hz' : d z' = -1 := by
      change d (↑wallLaurentUnit⁻¹ : L₁) = -1
      rw [← zpow_neg_one wallLaurentUnit, wallLaurentUnit_zpow]
      simp [d]
    have h₁ : d (1 : L₁) = 0 := by
      change d (diagonalLaurentMonomial (fun _ : Fin 1 ↦ 0)) = 0
      simp [d]
    have hA : d ((z + z') * algebraMap ℂ L₁ (1 / 2) - 1) = 0 := by
      rw [mul_comm, ← Algebra.smul_def, map_sub, map_smul, map_add, hz, hz', h₁]
      norm_num
    have hB : d ((z - z') * algebraMap ℂ L₁ (1 / 2)) = 1 := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, map_sub, hz, hz']
      norm_num
    ext i j
    change d ((1 : Matrix Idx Idx L₁) i j +
      ((z + z') * algebraMap ℂ L₁ (1 / 2) - 1) *
        algebraMap ℂ L₁ (algebraMap ℝ ℂ (wallActiveProjection p q i j)) +
      ((z - z') * algebraMap ℂ L₁ (1 / 2)) *
        algebraMap ℂ L₁ (((-Complex.I) •
          (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)) i j)) = _
    rw [map_add, map_add, mul_comm _ (algebraMap ℂ L₁ (algebraMap ℝ ℂ _)), ← Algebra.smul_def,
      map_smul, hA, smul_zero, add_zero, mul_comm _ (algebraMap ℂ L₁ _), ← Algebra.smul_def,
      map_smul, hB, smul_eq_mul, mul_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h₁]
  apply Subtype.ext
  apply (e).injective
  apply Subtype.ext
  have hleft : (e ((Q).inclusion (coordinateTangentMap φ tangent)).val).val =
      (wallCircleLaurentMatrix p q).map d := by
    change (e ((P).inclusion (coordinateTangentMap r (coordinateTangentMap φ tangent)))).val = _
    change (symplecticComplexification (symplecticComplexification.symm
      (compactDefiningSymplecticLieHom n (coordinateTangentMap r (coordinateTangentMap φ tangent))))).val = _
    rw [LieEquiv.apply_symm_apply]
    change compactDefiningMatrixLieHom n (coordinateTangentMap r (coordinateTangentMap φ tangent)) = _
    refine (wallCompact_derivative c (coordinateTangentMap φ tangent)).trans ?_
    refine (wallTangent_map φ tangent (lemma47SplitCompactDefiningMatrix c)).trans ?_
    exact (congrArg (fun V : Matrix Idx Idx L₁ ↦ V.map (tangentFunctional L₁ tangent)) hW).trans
      (congrArg (fun d' : L₁ →ₗ[ℂ] ℂ ↦ (wallCircleLaurentMatrix p q).map d')
        (diagonalLaurentTangent_functional (0 : Fin 1)))
  have hplane : RealPlane.planeH = (-Complex.I) •
      (TauCeti.slFinTwoBasis ℂ 0 - TauCeti.slFinTwoBasis ℂ 1) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RealPlane.planeH, TauCeti.slFinTwoBasis_apply]
  refine hleft.trans ?_
  rw [hM, hplane, map_smul, map_sub, zeroSignFlagWallRankOneLieHom_basis,
    zeroSignFlagWallRankOneLieHom_basis]
  ext i j
  change _ = (e ((-Complex.I) • (((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p) -
    ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q)))).val i j
  rw [map_smul, map_sub]
  change _ = (-Complex.I) * ((e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val i j -
    (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q)).val i j)
  rw [wallRoot_complex_entry, wallRoot_complex_entry]
  simp [wallCompactRotationGenerator, wallRealRootVector, Complex.ofReal_sub]

private abbrev wallAxis : Idx → Fin n := Sum.elim id id

private theorem wallNativePhase_blocks (entry : Fin n → ℂ) (H : Matrix Idx Idx ℂ) (a b : ℂ) :
    let matrix := 1 + a • Matrix.diagonal (Sum.elim entry entry) + b • H
    matrix.toBlocks₁₁ + Complex.I • matrix.toBlocks₁₂ =
      1 + a • Matrix.diagonal entry + b • (H.toBlocks₁₁ + Complex.I • H.toBlocks₁₂) := by
  intro matrix
  ext i j
  by_cases hij : i = j <;>
    simp [matrix, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply, Matrix.diagonal_apply,
      hij, smul_eq_mul] <;> ring

private def wallNativeGenerator (p q : Idx) : Matrix (Fin n) (Fin n) ℂ :=
  let H := (-Complex.I) • (wallCompactRotationGenerator p q).map (algebraMap ℝ ℂ)
  H.toBlocks₁₁ + Complex.I • H.toBlocks₁₂

private theorem wallActiveProjection_complex (p q : Idx) :
    let entry (i : Fin n) : ℂ := if i = wallAxis p ∨ i = wallAxis q then 1 else 0
    (wallActiveProjection p q).map (algebraMap ℝ ℂ) = Matrix.diagonal (Sum.elim entry entry) := by
  intro entry
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with i | i <;> by_cases hi : i = wallAxis p ∨ i = wallAxis q <;>
      simp [wallActiveProjection, zeroSignWallActiveAxes, wallAxis, entry, hi]
  · simp [wallActiveProjection, Matrix.diagonal_apply_ne _ hij]

private theorem wallCircle_definingMatrix_eval (pt : C →ₐ[ℂ] ℂ) :
    (compactComplexDefiningMatrix n).map (pt.comp (r).toAlgHom) =
      (lemma47SplitCompactPointsEquiv c pt).val := rfl

private theorem wallCircle_definingMatrix (matrix : lemma47SplitCompactMatrixPoints c ℂ) :
    (compactComplexDefiningMatrix n).map
      (((lemma47SplitCompactPointsEquiv c).symm matrix).comp (r).toAlgHom) = matrix.val :=
  (wallCircle_definingMatrix_eval c ((lemma47SplitCompactPointsEquiv c).symm matrix)).trans
    (congrArg Subtype.val ((lemma47SplitCompactPointsEquiv c).apply_symm_apply matrix))

private theorem wallCircle_nativeMatrix {p q : Idx} (hc : w c p = w c q)
    (hne : p ≠ q) (z : ℂˣ) :
    let g := (BialgHom.mapDomain r) (zeroSignWallCircleHom c hc hne z)
    ((originalNativeSymplecticMatrixCoordinates n).points g).val =
      1 + (((z : ℂ) + (↑z⁻¹ : ℂ)) / 2 - 1) •
        Matrix.diagonal (fun i ↦ if i = wallAxis p ∨ i = wallAxis q then 1 else 0) +
      (((z : ℂ) - (↑z⁻¹ : ℂ)) / 2) • wallNativeGenerator p q := by
  intro g
  have hW : (compactComplexDefiningMatrix n).map g.ofConv = wallCircleMatrix p q z := by
    exact wallCircle_definingMatrix c ⟨wallCircleMatrix p q z, wallCircleMatrix_forms c hc hne z⟩
  refine (lemma47NativeCompactPhase_matrix g).trans ?_
  refine (congrArg (fun X : Matrix Idx Idx ℂ ↦ X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂) hW).trans ?_
  unfold wallCircleMatrix
  rw [wallActiveProjection_complex]
  exact wallNativePhase_blocks (fun i ↦ if i = wallAxis p ∨ i = wallAxis q then 1 else 0) _ _ _

private theorem wallNativeGenerator_pair {p q : Idx} (h : wallAxis p ≠ wallAxis q) :
    ∃ α β : ℂ, α * β = 1 ∧ wallNativeGenerator p q =
      Matrix.single (wallAxis q) (wallAxis p) α + Matrix.single (wallAxis p) (wallAxis q) β := by
  have hpq : p ≠ q := fun he ↦ h (congrArg wallAxis he)
  have he := wallRoot_matrix hpq.symm
  have hf := wallRoot_matrix hpq
  rw [if_neg h.symm] at he
  rw [if_neg h] at hf
  rcases p with i | i <;> rcases q with j | j
  · refine ⟨-Complex.I, Complex.I, by simp [Complex.I_sq], ?_⟩
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf, oppositeSignedSplitAxis,
      wallPartnerSign, wallAxisUpper, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;>
      split_ifs <;> simp
  · refine ⟨-1, -1, by norm_num, ?_⟩
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf, oppositeSignedSplitAxis,
      wallPartnerSign, wallAxisUpper, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;>
      split_ifs <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]
  · refine ⟨1, 1, by norm_num, ?_⟩
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf, oppositeSignedSplitAxis,
      wallPartnerSign, wallAxisUpper, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;>
      split_ifs <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]
  · refine ⟨-Complex.I, Complex.I, by simp [Complex.I_sq], ?_⟩
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf, oppositeSignedSplitAxis,
      wallPartnerSign, wallAxisUpper, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;>
      split_ifs <;> simp

private theorem wallNativeGenerator_end {p q : Idx} (h : wallAxis p = wallAxis q) (hne : p ≠ q) :
    wallNativeGenerator p q = Matrix.single (wallAxis p) (wallAxis p) 1 ∨
      wallNativeGenerator p q = Matrix.single (wallAxis p) (wallAxis p) (-1) := by
  have he := wallRoot_matrix hne.symm
  have hf := wallRoot_matrix hne
  rw [if_pos h.symm, add_zero] at he
  rw [if_pos h, add_zero] at hf
  rcases p with i | i <;> rcases q with j | j <;> change i = j at h <;> subst j
  · exact (hne rfl).elim
  · right
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;> split_ifs <;> simp [Complex.I_sq]
  · left
    ext k l
    simp [wallNativeGenerator, wallCompactRotationGenerator, he, hf,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.single_apply] <;> split_ifs <;> simp [Complex.I_sq]
  · exact (hne rfl).elim

private theorem wallNative_pair_conjugated {i j : Fin n} (hij : i ≠ j)
    (α β : ℂ) (hαβ : α * β = 1) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ z : ℂˣ,
      let d := Matrix.single i i (1 : ℂ) + Matrix.single j j 1
      let h := Matrix.single j i α + Matrix.single i j β
      let m := 1 + (((z : ℂ) + (↑z⁻¹ : ℂ)) / 2 - 1) • d +
        (((z : ℂ) - (↑z⁻¹ : ℂ)) / 2) • h
      m * g.val = g.val * (1 + Matrix.single i i ((z : ℂ) - 1) +
        Matrix.single j j ((↑z⁻¹ : ℂ) - 1)) := by
  let Eij := Matrix.single (m := Fin n) (n := Fin n) (α := ℂ)
  let changeOfBasis := 1 + Eij i j 1 + Eij j i α - Eij j j (α + 1)
  let inverseMatrix := 1 - Eij i i (1 / 2) + Eij i j (β / 2) + Eij j i (1 / 2) - Eij j j (β / 2 + 1)
  have hST : changeOfBasis * inverseMatrix = 1 := by
    dsimp only [changeOfBasis, inverseMatrix, Eij]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    ext k l
    by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hi' : i = l <;> by_cases hj' : j = l <;>
      simp_all [Matrix.single_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply] <;>
      ring_nf <;> norm_num [hαβ]
  refine ⟨⟨changeOfBasis, inverseMatrix, hST, (mul_eq_one_comm.mp hST)⟩, ?_⟩
  intro z d h m
  change m * changeOfBasis = changeOfBasis * (1 + Eij i i ((z : ℂ) - 1) + Eij j j ((↑z⁻¹ : ℂ) - 1))
  dsimp only [m, d, h, changeOfBasis, Eij]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  ext k l
  by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hi' : i = l <;> by_cases hj' : j = l <;>
    simp_all [Matrix.single_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring_nf <;>
    first
    | linear_combination (((z : ℂ) - (z : ℂ)⁻¹) / 2) * hαβ
    | linear_combination (-(((z : ℂ) - (z : ℂ)⁻¹) / 2)) * hαβ

set_option maxHeartbeats 500000 in
/-- The same original wall circle is conjugate to a native exchange
circle, or to a native end circle with one of its two orientations. -/
theorem zeroSignWallCircleHom_nativeConjugacy {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    let G := fun z ↦ (BialgHom.mapDomain r) (zeroSignWallCircleHom c hc hne z)
    (∃ g : WithConv (A →ₐ[ℂ] ℂ), ∀ z,
      G z = g * nativeExchangePoint (wallAxis p) (wallAxis q) z * g⁻¹) ∨
    (∀ z, G z = nativeAxisPoint (wallAxis p) z) ∨
    (∀ z, G z = nativeAxisPoint (wallAxis p) z⁻¹) := by
  intro G
  letI : Group (WithConv (A →ₐ[ℂ] ℂ)) := AlgHom.convGroupOfSemiring
  let nativePoints := (originalNativeSymplecticMatrixCoordinates n).points
  by_cases hij : wallAxis p = wallAxis q
  · have hD : Matrix.diagonal (fun i ↦ if i = wallAxis p ∨ i = wallAxis q then (1 : ℂ) else 0) =
        Matrix.single (wallAxis p) (wallAxis p) 1 := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.diagonal_apply, Matrix.single_apply, ← hij, eq_comm]
      · have hn : ¬(wallAxis p = i ∧ wallAxis p = j) := fun he ↦ h (he.1.symm.trans he.2)
        simp [Matrix.diagonal_apply_ne _ h, Matrix.single_apply, hn]
    rcases wallNativeGenerator_end hij hne with hh | hh
    · right; left
      intro z
      apply lemma47NativePoint_injective n
      apply Units.ext
      rw [wallCircle_nativeMatrix c hc hne z, nativeAxisPoint_matrix, hD, hh]
      ext i j
      by_cases hi : wallAxis p = i <;> by_cases hj : wallAxis p = j <;>
        simp [Matrix.single_apply, hi, hj, smul_eq_mul] <;> split_ifs <;> ring
    · right; right
      intro z
      apply lemma47NativePoint_injective n
      apply Units.ext
      rw [wallCircle_nativeMatrix c hc hne z, nativeAxisPoint_matrix, hD, hh]
      ext i j
      by_cases hi : wallAxis p = i <;> by_cases hj : wallAxis p = j <;>
        simp [Matrix.single_apply, hi, hj, smul_eq_mul] <;> split_ifs <;> ring
  · obtain ⟨α, β, hαβ, hh⟩ := wallNativeGenerator_pair hij
    obtain ⟨g, hg⟩ := wallNative_pair_conjugated hij α β hαβ
    let g' := lemma47NativePointOfMatrix n g
    have hg' : nativePoints g' = g := lemma47NativePointOfMatrix_apply n g
    left
    refine ⟨g', fun z ↦ ?_⟩
    have hD : Matrix.diagonal (fun i ↦ if i = wallAxis p ∨ i = wallAxis q then (1 : ℂ) else 0) =
        Matrix.single (wallAxis p) (wallAxis p) 1 + Matrix.single (wallAxis q) (wallAxis q) 1 := by
      ext i j
      by_cases h : i = j
      · subst j
        by_cases hi : wallAxis p = i
        · have hj : wallAxis q ≠ i := fun hj ↦ hij (hi.trans hj.symm)
          simp [Matrix.diagonal_apply, Matrix.single_apply, hi, hj, eq_comm]
        · by_cases hj : wallAxis q = i
          · simp [Matrix.diagonal_apply, Matrix.single_apply, hi, Ne.symm hi, hj]
          · simp [Matrix.diagonal_apply, Matrix.single_apply, hi, hj, Ne.symm hi, Ne.symm hj]
      · have hp : ¬(wallAxis p = i ∧ wallAxis p = j) := fun he ↦ h (he.1.symm.trans he.2)
        have hq : ¬(wallAxis q = i ∧ wallAxis q = j) := fun he ↦ h (he.1.symm.trans he.2)
        simp [Matrix.diagonal_apply_ne _ h, Matrix.single_apply, hp, hq]
    have hprod : nativePoints (G z) * g = g * nativePoints (nativeExchangePoint (wallAxis p) (wallAxis q) z) := by
      apply Units.ext
      change (nativePoints (G z)).val * g.val = g.val * (nativePoints (nativeExchangePoint (wallAxis p) (wallAxis q) z)).val
      rw [wallCircle_nativeMatrix c hc hne z, hD, hh, nativeExchangePoint_matrix hij]
      exact hg z
    apply lemma47NativePoint_injective n
    change nativePoints (G z) = nativePoints (g' * nativeExchangePoint (wallAxis p) (wallAxis q) z * g'⁻¹)
    rw [map_mul, map_mul, map_inv nativePoints g', hg']
    calc
      nativePoints (G z) = (nativePoints (G z) * g) * g⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = _ := congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ x * g⁻¹) hprod

include hf in
/-- A diagonal sign point evaluated on the actual compact wall
coordinates has the same diagonal sign matrix. -/
theorem zeroSignWallSignPoint_matrix (U : Finset (Fin n)) :
    (lemma47SplitCompactPointsEquiv c ((zeroSignPointOfSubset U).comp f.toAlgHom)).val =
      Matrix.diagonal (fun i : Idx ↦ if Sum.elim id id i ∈ U then (-1 : ℂ) else 1) := by
  have hf' : f.toAlgHom.comp (r).toAlgHom = zeroSignRestrictionAlgHom n :=
    congrArg (fun u : A →ₐc[ℂ] B ↦ u.toAlgHom) hf
  have hm := congrArg (fun u : A →ₐ[ℂ] B ↦ (compactComplexDefiningMatrix n).map u) hf'
  have hsign := hm.trans ((zeroSignRestrictionAlgHom_matrix n).trans (zeroSignMatrix_diagonal n))
  refine (wallCircle_definingMatrix_eval c ((zeroSignPointOfSubset U).comp f.toAlgHom)).symm.trans ?_
  refine (congrArg (fun X : Matrix Idx Idx B ↦ X.map (zeroSignPointOfSubset U)) hsign).trans ?_
  rw [Matrix.diagonal_map (map_zero (zeroSignPointOfSubset U))]
  apply congrArg Matrix.diagonal
  funext i
  cases i <;> exact zeroSignPointOfSubset_coordinate U _

include hf in
/-- The circle's order-two point is exactly the original sign point
negative on the active axes, including the one-axis end case. -/
theorem zeroSignWallCirclePoint_neg_one {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    zeroSignWallCirclePoint c hc hne (-1) =
      (zeroSignPointOfSubset (zeroSignWallActiveAxes p q)).comp f.toAlgHom := by
  apply (lemma47SplitCompactPointsEquiv c).injective
  apply Subtype.ext
  rw [zeroSignWallCirclePoint, Equiv.apply_symm_apply, zeroSignWallSignPoint_matrix c f hf]
  ext i j
  by_cases h : i = j
  · subst j
    rcases i with i | i <;> by_cases hi : i ∈ zeroSignWallActiveAxes p q <;>
      norm_num [wallCircleMatrix, wallActiveProjection, Matrix.diagonal_apply_eq,
        Matrix.one_apply, zeroSignPointOfSubset_coordinate, hi]
  · norm_num [wallCircleMatrix, wallActiveProjection, Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

set_option maxHeartbeats 670000 in
/-- Evaluation of the actual wall induction intertwines its circle
order-two action with the parity of the prescribed sign subset. -/
theorem zeroSignFlagStageCircle_evaluation_neg_one {p q : Idx}
    (hc : w c p = w c q) (hne : p ≠ q)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n)) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let ε := (M).parameterEvaluation hQ ξ Z
    ∀ v : X.V, ε (atPoint (zeroSignWallCirclePoint c hc hne (-1)) X.coaction v) =
      (-1 : ℂ) ^ zeroSignWallParity U p q • ε v := by
  intro Z ξ hQ X ε v
  let u := zeroSignPointOfSubset (zeroSignWallActiveAxes p q)
  have he := (M).parameterEvaluation_atPoint hQ ξ Z rfl u v
  exact (congrArg (fun z : C →ₐ[ℂ] ℂ ↦ ε (atPoint z X.coaction v))
      (zeroSignWallCirclePoint_neg_one c f hf hc hne)).trans
    (he.symm.trans (zeroSignWallParity_evaluation U p q (ε v)))

private theorem wallCompact_commute_iff (X : Matrix Idx Idx ℂ) :
    Commute X ((symplecticComplexification
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val.map (algebraMap ℂ ℂ)) ↔
      ∀ i j : Idx, w c i ≠ w c j → X i j = 0 := by
  have hmap (Y : Matrix Idx Idx ℂ) : Y.map (algebraMap ℂ ℂ) = Y :=
    Matrix.ext fun _ _ ↦ Algebra.algebraMap_self_apply _
  rw [hmap, lemma47ComplexSplitElement_matrix]
  exact commute_realDiagonal_iff_support (w c) X

/-- A compact split stabilizer has no entries between distinct
signed grading fibres. -/
theorem splitFlagCompactPoint_support (g : C →ₐ[ℂ] ℂ) {i j : Idx}
    (hij : w c i ≠ w c j) :
    (lemma47SplitCompactPointsEquiv c g).val i j = 0 := by
  exact (wallCompact_commute_iff c _).mp
    (lemma47SplitCompactPointsEquiv c g).property.2.2 i j hij

include ha in
/-- A compact point of a single wall has off-diagonal entries only in
the active two-dimensional block and its symplectic partner. -/
theorem zeroSignWallCompactPoint_offDiagonal {p q : Idx} (hpq : w a p < w a q)
    (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (g : C →ₐ[ℂ] ℂ) {i j : Idx} (hij : i ≠ j)
    (hg : (lemma47SplitCompactPointsEquiv c g).val i j ≠ 0) :
    (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨
      (i = opp p ∧ j = opp q) ∨ (i = opp q ∧ j = opp p) := by
  have hc' : w c i = w c j :=
    not_not.mp fun h ↦ hg (splitFlagCompactPoint_support c g h)
  rcases lt_or_gt_of_ne (ha.ne hij) with h | h
  · rcases signedFlagWall_ordered_collision hpq h hc hc' hs with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr h'))
  · rcases signedFlagWall_ordered_collision hpq h hc hc'.symm hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr (Or.inl ⟨h₂, h₁⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₁⟩))

include ha in
/-- The spectator coordinates of the actual compact wall group remain
independent signs. In particular they carry no additional circle weight. -/
theorem zeroSignWallCompactPoint_spectator {p q : Idx} (hpq : w a p < w a q)
    (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (g : C →ₐ[ℂ] ℂ) (i : Idx) (hi : Sum.elim id id i ∉ zeroSignWallActiveAxes p q) :
    let X := (lemma47SplitCompactPointsEquiv c g).val
    (∀ j, j ≠ i → X j i = 0 ∧ X i j = 0) ∧ (X i i = 1 ∨ X i i = -1) := by
  intro X
  have hop (j : Idx) : Sum.elim id id (opp j) = Sum.elim id id j := by cases j <;> rfl
  have hpos : i ≠ p ∧ i ≠ q ∧ i ≠ opp p ∧ i ≠ opp q := by
    simp only [zeroSignWallActiveAxes, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ⟨fun h ↦ hi.1 (congrArg (Sum.elim id id) h),
      fun h ↦ hi.2 (congrArg (Sum.elim id id) h),
      fun h ↦ hi.1 ((congrArg (Sum.elim id id) h).trans (hop p)),
      fun h ↦ hi.2 ((congrArg (Sum.elim id id) h).trans (hop q))⟩
  have hz (j : Idx) (hj : j ≠ i) : X j i = 0 ∧ X i j = 0 := by
    constructor <;> by_contra hn
    · have h := zeroSignWallCompactPoint_offDiagonal a c ha hpq hc hs g hj hn
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    · have h := zeroSignWallCompactPoint_offDiagonal a c ha hpq hc hs g hj.symm hn
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
  refine ⟨hz, ?_⟩
  have ho := congrArg (fun matrix : Matrix Idx Idx ℂ ↦ matrix i i)
    (lemma47SplitCompactPointsEquiv c g).property.2.1
  change (X.transpose * X) i i = (1 : Matrix Idx Idx ℂ) i i at ho
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_eq_single i] at ho
  · change X i i * X i i = 1 at ho
    exact mul_self_eq_one_iff.mp ho
  · intro j hj
    rw [Matrix.transpose_apply, (hz j hj).1, zero_mul]

private theorem wallOpp_involutive (i : Idx) : opp (opp i) = i := by cases i <;> rfl
private theorem wallOpp_ne (i : Idx) : i ≠ opp i := by cases i <;> simp [oppositeSignedSplitAxis]
private theorem wallOpp_axis (i : Idx) : Sum.elim id id (opp i) = Sum.elim id id i := by cases i <;> rfl

private def wallDefiningSign : Idx → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Commutation with the original symplectic matrix determines the
partner block, including its signs, from the primary compact block. -/
private theorem wallCompactPoint_partner (g : C →ₐ[ℂ] ℂ) (i j : Idx) :
    let X := (lemma47SplitCompactPointsEquiv c g).val
    X (opp i) (opp j) = wallDefiningSign i * wallDefiningSign j * X i j := by
  intro X
  have hX := (lemma47SplitCompactPointsEquiv c g).property
  have hJ := compact_symplectic_commute_J X hX.1 hX.2.1
  have hB : X.toBlocks₁₁ = X.toBlocks₂₂ ∧ X.toBlocks₁₂ = -X.toBlocks₂₁ := by
    have h := hJ.eq
    rw [← Matrix.fromBlocks_toBlocks X, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add] at h
    exact ⟨neg_injective h.2.1, h.1⟩
  have h₁ (s t : Fin n) : X (.inl s) (.inl t) = X (.inr s) (.inr t) :=
    congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y s t) hB.1
  have h₂ (s t : Fin n) : X (.inl s) (.inr t) = -X (.inr s) (.inl t) :=
    congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y s t) hB.2
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [oppositeSignedSplitAxis, wallDefiningSign, Sum.elim_inl, Sum.elim_inr,
      one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  · exact (h₁ i j).symm
  · exact (neg_neg _).symm.trans (congrArg Neg.neg (h₂ i j).symm)
  · exact h₂ i j
  · exact h₁ i j

private def wallPlaneAxis (p q : Idx) : Fin 2 → Idx := ![q, p]

private theorem wallPlaneAxis_injective {p q : Idx} (hne : p ≠ q) :
    Function.Injective (wallPlaneAxis p q) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim

include ha in
private theorem wallCompactPoint_plane_column {p q : Idx} (hpq : w a p < w a q)
    (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (g : C →ₐ[ℂ] ℂ) (i : Idx) (v : Fin 2) (hip : i ≠ p) (hiq : i ≠ q) :
    (lemma47SplitCompactPointsEquiv c g).val i (wallPlaneAxis p q v) = 0 := by
  fin_cases v
  · change (lemma47SplitCompactPointsEquiv c g).val i q = 0
    by_contra hn
    rcases zeroSignWallCompactPoint_offDiagonal a c ha hpq hc hs g hiq hn with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hip rfl
    · exact hiq rfl
    · exact wallOpp_ne q he
    · exact hip (by rw [he, wallOpp_involutive])
  · change (lemma47SplitCompactPointsEquiv c g).val i p = 0
    by_contra hn
    rcases zeroSignWallCompactPoint_offDiagonal a c ha hpq hc hs g hip hn with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hip rfl
    · exact hiq rfl
    · exact hiq (by rw [he, wallOpp_involutive])
    · exact wallOpp_ne p he

private theorem wallPlane_sum {p q : Idx} (hne : p ≠ q) (F : Idx → ℂ)
    (h : ∀ i, i ≠ p → i ≠ q → F i = 0) : ∑ i, F i = F q + F p := by
  have hqp : q ∉ ({p} : Finset Idx) := by simpa only [Finset.mem_singleton] using hne.symm
  rw [← Finset.sum_subset (s₁ := ({q, p} : Finset Idx)) (Finset.subset_univ _)]
  · rw [Finset.sum_insert hqp, Finset.sum_singleton]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact h i hi.2 hi.1

private theorem wallCompactPoint_plane_orthogonal_of_columns {p q : Idx}
    (hne : p ≠ q)
    (g : C →ₐ[ℂ] ℂ)
    (hcolumns : ∀ (i : Idx) (v : Fin 2), i ≠ p → i ≠ q →
      (lemma47SplitCompactPointsEquiv c g).val i (wallPlaneAxis p q v) = 0) :
    let X := (lemma47SplitCompactPointsEquiv c g).val
    let planeMatrix := X.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
    planeMatrix.transpose * planeMatrix = 1 := by
  classical
  intro X planeMatrix
  ext i j
  have hX : X.transpose * X = 1 := (lemma47SplitCompactPointsEquiv c g).property.2.1
  have h := congrArg (fun matrix : Matrix Idx Idx ℂ ↦ matrix (wallPlaneAxis p q i) (wallPlaneAxis p q j)) hX
  have he : ∑ k, X k (wallPlaneAxis p q i) * X k (wallPlaneAxis p q j) =
      X q (wallPlaneAxis p q i) * X q (wallPlaneAxis p q j) +
        X p (wallPlaneAxis p q i) * X p (wallPlaneAxis p q j) := by
    apply wallPlane_sum hne
    intro k hkp hkq
    rw [show X k (wallPlaneAxis p q i) = 0 from hcolumns k i hkp hkq, zero_mul]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply, he, Matrix.one_apply,
    (wallPlaneAxis_injective hne).eq_iff] at h
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, planeMatrix, Matrix.submatrix_apply,
    wallPlaneAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply] using h

include ha in
private theorem wallCompactPoint_plane_orthogonal {p q : Idx} (hpq : w a p < w a q)
    (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (g : C →ₐ[ℂ] ℂ) :
    let X := (lemma47SplitCompactPointsEquiv c g).val
    let planeMatrix := X.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
    planeMatrix.transpose * planeMatrix = 1 := by
  have hne : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
  exact wallCompactPoint_plane_orthogonal_of_columns c hne g
    (wallCompactPoint_plane_column a c ha hpq hc hs g)

private theorem wallCompactPoint_end_det {p q : Idx} (hne : p ≠ q)
    (he : Sum.elim id id p = Sum.elim id id q)
    (g : C →ₐ[ℂ] ℂ)
    (hO : let planeMatrix := (lemma47SplitCompactPointsEquiv c g).val.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
      planeMatrix.transpose * planeMatrix = 1) :
    ((lemma47SplitCompactPointsEquiv c g).val.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)).det = 1 := by
  let X := (lemma47SplitCompactPointsEquiv c g).val
  let planeMatrix := X.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
  have hp : opp q = p := ((wall_same_axis.mp he).resolve_left hne).symm
  have hq : opp p = q := by rw [← hp, wallOpp_involutive]
  have hd := wallCompactPoint_partner c g q q
  have hh := wallCompactPoint_partner c g q p
  change X (opp q) (opp q) = _ at hd
  change X (opp q) (opp p) = _ at hh
  rw [hp] at hd
  rw [hp, hq] at hh
  have hsame : X p p = X q q := by
    cases q <;> simpa [wallDefiningSign] using hd
  have hneg : X p q = -X q p := by
    rw [← hp] at hh ⊢
    cases q <;> simpa [oppositeSignedSplitAxis, wallDefiningSign] using hh
  have ho := congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℂ ↦ matrix 0 0) hO
  change (planeMatrix.transpose * planeMatrix) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at ho
  simp [planeMatrix, wallPlaneAxis, Matrix.mul_apply, Fin.sum_univ_two, hneg, Matrix.one_apply] at ho
  change planeMatrix.det = 1
  rw [Matrix.det_fin_two]
  change X q q * X p p - X q p * X p q = 1
  rw [hsame, hneg]
  linear_combination ho

private theorem wallRotation_diagonal (p q i : Idx) : wallCompactRotationGenerator p q i i = 0 := by
  have h : wallCompactRotationGenerator p q i i = -wallCompactRotationGenerator p q i i :=
    congrArg (fun X : Matrix Idx Idx ℝ ↦ X i i) (wallCompactRotationGenerator_transpose p q)
  exact CharZero.eq_neg_self_iff.mp h

private theorem wallRotation_entry {p q : Idx} (hne : p ≠ q) :
    wallCompactRotationGenerator p q q p = 1 := by
  rw [wallCompactRotationGenerator, wallRoot_matrix hne.symm, wallRoot_matrix hne]
  by_cases h : Sum.elim id id p = Sum.elim id id q
  · rw [if_pos h.symm, if_pos h]
    simp [Matrix.single_apply, hne]
  · have ho : opp p ≠ q := fun he ↦ h ((wallOpp_axis p).symm.trans (congrArg (Sum.elim id id) he))
    rw [if_neg (Ne.symm h), if_neg h]
    simp [Matrix.single_apply, hne, ho, (wallOpp_ne q).symm]

private theorem wallCircleMatrix_plane {p q : Idx} (hne : p ≠ q) (z : ℂˣ) :
    let diagonalEntry := ((z : ℂ) + (↑z⁻¹ : ℂ)) / 2
    let offDiagonalEntry := (-Complex.I) * ((z : ℂ) - (↑z⁻¹ : ℂ)) / 2
    (wallCircleMatrix p q z).submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) = !![diagonalEntry, offDiagonalEntry; -offDiagonalEntry, diagonalEntry] := by
  intro diagonalEntry offDiagonalEntry
  have hqp := wallRotation_entry hne
  have hpq : wallCompactRotationGenerator p q p q = -1 := by
    have h : wallCompactRotationGenerator p q p q = -wallCompactRotationGenerator p q q p :=
      congrArg (fun X : Matrix Idx Idx ℝ ↦ X q p) (wallCompactRotationGenerator_transpose p q)
    exact h.trans (congrArg Neg.neg hqp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wallCircleMatrix, wallPlaneAxis, wallActiveProjection, Matrix.one_apply, hne, hne.symm,
      Matrix.diagonal_apply, zeroSignWallActiveAxes, diagonalEntry, offDiagonalEntry,
      wallRotation_diagonal, hqp, hpq] <;> ring

private theorem wallCircleMatrix_signed_plane {p q : Idx} (hne : p ≠ q) (z : ℂˣ)
    (s : Idx → ℂ) (δ : ℂ) (hp : s p = δ) (hq : s q = 1) :
    let x := ((z : ℂ) + (↑z⁻¹ : ℂ)) / 2
    let y := (-Complex.I) * ((z : ℂ) - (↑z⁻¹ : ℂ)) / 2
    !![x, y; -δ * y, δ * x] =
      (Matrix.diagonal s * wallCircleMatrix p q z).submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) := by
  intro x y
  let b := wallPlaneAxis p q
  have hm : (Matrix.diagonal s * wallCircleMatrix p q z).submatrix b b =
      Matrix.diagonal (s ∘ b) * (wallCircleMatrix p q z).submatrix b b := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.diagonal_mul] <;> rfl
  have hcircle : (wallCircleMatrix p q z).submatrix b b = !![x, y; -y, x] :=
    wallCircleMatrix_plane hne z
  change !![x, y; -δ * y, δ * x] = (Matrix.diagonal s * wallCircleMatrix p q z).submatrix b b
  rw [hm, hcircle]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [b, wallPlaneAxis, hp, hq]

private theorem wallPoint_circle_matrix {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) (z : ℂˣ) :
    (lemma47SplitCompactPointsEquiv c (zeroSignWallCirclePoint c hc hne z)).val =
      wallCircleMatrix p q z :=
  congrArg Subtype.val ((lemma47SplitCompactPointsEquiv c).apply_symm_apply
    ⟨wallCircleMatrix p q z, wallCircleMatrix_forms c hc hne z⟩)

include hf ha in
/-- Every compact point of a single line-only wall is the product of
an original inducing sign point and the active circle point. The
order of the factors agrees with the inducing evaluation. -/
theorem zeroSignWallCompactPoint_sign_mul_circle {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (g : WithConv (C →ₐ[ℂ] ℂ)) :
    ∃ (U : Finset (Fin n)) (z : ℂˣ),
      g = WithConv.toConv ((zeroSignPointOfSubset U).comp f.toAlgHom) *
        WithConv.toConv (zeroSignWallCirclePoint c hc
          (fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)) z) := by
  classical
  let X := (lemma47SplitCompactPointsEquiv c g.ofConv).val
  let planeMatrix := X.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
  let δ := planeMatrix.det
  let activeAxes := zeroSignWallActiveAxes p q
  have hne : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
  have hpA : Sum.elim id id p ∈ activeAxes := by simp [activeAxes, zeroSignWallActiveAxes]
  have hqA : Sum.elim id id q ∈ activeAxes := by simp [activeAxes, zeroSignWallActiveAxes]
  have hO : planeMatrix.transpose * planeMatrix = 1 := wallCompactPoint_plane_orthogonal a c ha hpq hc hs g.ofConv
  have hδ : δ = 1 ∨ δ = -1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  obtain ⟨z, hz⟩ := zeroSignWall_orthogonalPlane_factor planeMatrix hO
  let U := (Finset.univ.filter (fun i : Fin n ↦ i ∉ activeAxes ∧ X (.inl i) (.inl i) = -1)) ∪
    (if δ = -1 then {Sum.elim id id p} else ∅)
  let s (i : Idx) : ℂ := if Sum.elim id id i ∈ U then -1 else 1
  let C₁ := wallCircleMatrix p q z
  let k := WithConv.toConv ((zeroSignPointOfSubset U).comp f.toAlgHom) *
    WithConv.toConv (zeroSignWallCirclePoint c hc hne z)
  let Y := (lemma47SplitCompactPointsEquiv c k.ofConv).val
  have hY : Y = Matrix.diagonal s * C₁ :=
    (wallCompactPoint_mul_matrix c (WithConv.toConv ((zeroSignPointOfSubset U).comp f.toAlgHom))
      (WithConv.toConv (zeroSignWallCirclePoint c hc hne z))).trans
        (congrArg₂ (fun V W : Matrix Idx Idx ℂ ↦ V * W)
          (zeroSignWallSignPoint_matrix c f hf U) (wallPoint_circle_matrix c hc hne z))
  have hsp : s p = δ := by
    rcases hδ with h | h <;> norm_num [s, U, hpA, h]
  have hsq : s q = 1 := by
    by_cases h : δ = -1
    · have h' : Sum.elim id id q ≠ Sum.elim id id p := by
        intro he
        have hd : δ = 1 := wallCompactPoint_end_det c hne he.symm g.ofConv hO
        rw [hd] at h
        norm_num at h
      simp [s, U, hqA, h, h']
    · simp [s, U, hqA, h]
  have hplanes : planeMatrix = Y.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) := by
    rw [hY]
    exact hz.trans (wallCircleMatrix_signed_plane hne z s δ hsp hsq)
  have hsmall (i j : Fin 2) : X (wallPlaneAxis p q i) (wallPlaneAxis p q j) =
      Y (wallPlaneAxis p q i) (wallPlaneAxis p q j) :=
    congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ T i j) hplanes
  have hmatch (i j : Idx) (hi : i = p ∨ i = q) (hj : j = p ∨ j = q) : X i j = Y i j := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hsmall 1 1
    · exact hsmall 1 0
    · exact hsmall 0 1
    · exact hsmall 0 0
  have hpartner (i j : Idx) (hi : i = opp p ∨ i = opp q) (hj : j = opp p ∨ j = opp q) :
      X i j = Y i j := by
    as_aux_lemma =>
      have hx := wallCompactPoint_partner c g.ofConv (opp i) (opp j)
      have hy := wallCompactPoint_partner c k.ofConv (opp i) (opp j)
      simp only [wallOpp_involutive] at hx hy
      have hi' : opp i = p ∨ opp i = q := by rcases hi with rfl | rfl <;> simp [wallOpp_involutive]
      have hj' : opp j = p ∨ opp j = q := by rcases hj with rfl | rfl <;> simp [wallOpp_involutive]
      exact hx.trans ((congrArg (fun x ↦ wallDefiningSign (opp i) * wallDefiningSign (opp j) * x)
        (hmatch (opp i) (opp j) hi' hj')).trans hy.symm)
  have hentries : X = Y := by
    as_aux_lemma =>
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : Sum.elim id id i ∈ activeAxes
        · have hax : Sum.elim id id i = Sum.elim id id p ∨ Sum.elim id id i = Sum.elim id id q := by
            simpa [activeAxes, zeroSignWallActiveAxes] using hi
          rcases hax with he | he <;> rcases wall_same_axis.mp he with h | h <;> subst i
          · exact hmatch p p (Or.inl rfl) (Or.inl rfl)
          · exact hpartner (opp p) (opp p) (Or.inl rfl) (Or.inl rfl)
          · exact hmatch q q (Or.inr rfl) (Or.inr rfl)
          · exact hpartner (opp q) (opp q) (Or.inr rfl) (Or.inr rfl)
        · let a₀ := Sum.elim id id i
          have hi₀ : X i i = X (.inl a₀) (.inl a₀) := by
            rcases i with i | i
            · rfl
            · simpa [a₀, oppositeSignedSplitAxis, wallDefiningSign] using
                wallCompactPoint_partner c g.ofConv (.inl i) (.inl i)
          have hsign : X i i = 1 ∨ X i i = -1 :=
            (zeroSignWallCompactPoint_spectator a c ha hpq hc hs g.ofConv i hi).2
          have hCi : C₁ i i = 1 := by
            change Sum.elim id id i ∉ zeroSignWallActiveAxes p q at hi
            simp [C₁, wallCircleMatrix, wallActiveProjection, wallRotation_diagonal, hi,
              Matrix.diagonal_apply_eq, Matrix.one_apply]
          rw [hY, Matrix.diagonal_mul, hCi, mul_one]
          have hp' : Sum.elim id id i ≠ Sum.elim id id p := fun h ↦ hi (h.symm ▸ hpA)
          have hm : Sum.elim id id i ∈ U ↔ X i i = -1 := by
            have haxis : X (.inl (Sum.elim id id i)) (.inl (Sum.elim id id i)) = X i i := hi₀.symm
            by_cases hδ' : δ = -1 <;> simp [U, hi, hp', hδ', haxis]
          change X i i = if Sum.elim id id i ∈ U then (-1 : ℂ) else 1
          simp only [hm]
          rcases hsign with h | h <;> norm_num [h]
      · have hentry (t : C →ₐ[ℂ] ℂ) (ht : (lemma47SplitCompactPointsEquiv c t).val i j ≠ 0) :
            X i j = Y i j := by
          rcases zeroSignWallCompactPoint_offDiagonal a c ha hpq hc hs t hij ht with
            ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact hmatch i j (Or.inl hi) (Or.inr hj)
          · exact hmatch i j (Or.inr hi) (Or.inl hj)
          · exact hpartner i j (Or.inl hi) (Or.inr hj)
          · exact hpartner i j (Or.inr hi) (Or.inl hj)
        by_cases hx : X i j = 0
        · by_cases hy : Y i j = 0
          · exact hx.trans hy.symm
          · exact hentry k.ofConv hy
        · exact hentry g.ofConv hx
  exact ⟨U, z, WithConv.ofConv_injective
    ((lemma47SplitCompactPointsEquiv c).injective (Subtype.ext hentries))⟩

/-- Restriction through the finer compact group preserves the defining
matrix. The matrix determines the point in the coarser compact group. -/
private theorem splitFlagCompactPoint_fine_eq
    (rFine : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hrFine : rFine.comp (lemma47SplitCompactComplexRestriction c) =
      lemma47SplitCompactComplexRestriction a)
    (b : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a) →ₐ[ℂ] ℂ)
    (k : WithConv (C →ₐ[ℂ] ℂ))
    (hb : (lemma47SplitCompactPointsEquiv a b).val =
      (lemma47SplitCompactPointsEquiv c k.ofConv).val) :
    WithConv.toConv (b.comp rFine.toAlgHom) = k := by
  have hf' : rFine.toAlgHom.comp (r).toAlgHom =
      (lemma47SplitCompactComplexRestriction a).toAlgHom :=
    congrArg (fun u : A →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a) ↦ u.toAlgHom) hrFine
  have hcomp := (AlgHom.comp_assoc b rFine.toAlgHom (r).toAlgHom).trans
    (congrArg (fun u : A →ₐ[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a) ↦ b.comp u) hf')
  have hmat := congrArg (fun u : A →ₐ[ℂ] ℂ ↦ (compactComplexDefiningMatrix n).map u) hcomp
  have hrestrict : (lemma47SplitCompactPointsEquiv c (b.comp rFine.toAlgHom)).val =
      (lemma47SplitCompactPointsEquiv a b).val :=
    (wallCircle_definingMatrix_eval c (b.comp rFine.toAlgHom)).symm.trans
      (hmat.trans (wallCircle_definingMatrix_eval a b))
  exact WithConv.ofConv_injective
    ((lemma47SplitCompactPointsEquiv c).injective (Subtype.ext (hrestrict.trans hb)))

private theorem wallCircle_mul_cancel {T : Type*} [Monoid T]
    (circle : ℂˣ →* T) (g b : T) (z : ℂˣ) (hb : b = g * circle z⁻¹) :
    g = b * circle z := by
  rw [hb, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- At a two-dimensional exchange or end wall, the compact point
factors as a point of the inducing compact group followed by a point
of the active circle. All spectator blocks are retained as full
matrix blocks in the first factor. -/
theorem splitFlagCompactPoint_fine_mul_circle {p q : Idx}
    (hne : p ≠ q) (hc : w c p = w c q)
    (rFine : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hrFine : rFine.comp (lemma47SplitCompactComplexRestriction c) =
      lemma47SplitCompactComplexRestriction a)
    (hplane : ∀ k : Idx, w c k = w c p ↔ k = p ∨ k = q)
    (hcross : ∀ i j : Idx, w c i = w c j → w a i ≠ w a j →
      (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨
      (i = opp p ∧ j = opp q) ∨ (i = opp q ∧ j = opp p))
    (g : WithConv (C →ₐ[ℂ] ℂ)) :
    ∃ (b : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a) →ₐ[ℂ] ℂ) (z : ℂˣ),
      g = WithConv.toConv (b.comp rFine.toAlgHom) * zeroSignWallCircleHom c hc hne z := by
  classical
  let X := (lemma47SplitCompactPointsEquiv c g.ofConv).val
  let planeMatrix := X.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q)
  have hcolumns (i : Idx) (v : Fin 2) (hip : i ≠ p) (hiq : i ≠ q) :
      X i (wallPlaneAxis p q v) = 0 := by
    have hn : w c i ≠ w c p := fun he ↦ ((hplane i).mp he).elim hip hiq
    apply splitFlagCompactPoint_support c g.ofConv
    fin_cases v
    · exact fun he ↦ hn (he.trans hc.symm)
    · exact hn
  have hO : planeMatrix.transpose * planeMatrix = 1 :=
    wallCompactPoint_plane_orthogonal_of_columns c hne g.ofConv hcolumns
  obtain ⟨z, hz⟩ := zeroSignWall_orthogonalPlane_factor planeMatrix hO
  let circle := zeroSignWallCircleHom c hc hne
  let k := g * circle z⁻¹
  let Y := (lemma47SplitCompactPointsEquiv c k.ofConv).val
  let R := wallCircleMatrix p q z⁻¹
  have hY : Y = X * R :=
    (wallCompactPoint_mul_matrix c g (circle z⁻¹)).trans
      (congrArg (fun W : Matrix Idx Idx ℂ ↦ X * W) (wallPoint_circle_matrix c hc hne z⁻¹))
  have hrow (u : Fin 2) (i : Idx) (hip : i ≠ p) (hiq : i ≠ q) :
      X (wallPlaneAxis p q u) i = 0 := by
    have hn : w c i ≠ w c p := fun he ↦ ((hplane i).mp he).elim hip hiq
    apply splitFlagCompactPoint_support c g.ofConv
    fin_cases u
    · exact fun he ↦ hn (he.symm.trans hc.symm)
    · exact hn.symm
  have hprod : Y.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) =
      planeMatrix * R.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) := by
    ext i j
    rw [hY, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_two]
    exact wallPlane_sum hne (fun u ↦ X (wallPlaneAxis p q i) u * R u (wallPlaneAxis p q j))
      (fun u hup huq ↦ by rw [hrow i u hup huq, zero_mul])
  have hOff : Y p q = 0 ∧ Y q p = 0 := by
    as_aux_lemma =>
      have hR := wallCircleMatrix_plane hne z⁻¹
      change R.submatrix (wallPlaneAxis p q) (wallPlaneAxis p q) = _ at hR
      have h := hprod
      rw [hz, hR] at h
      have h01 := congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℂ ↦ matrix 0 1) h
      have h10 := congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℂ ↦ matrix 1 0) h
      exact ⟨h10.trans (by simp [Matrix.mul_fin_two, inv_inv] <;> ring),
        h01.trans (by simp [Matrix.mul_fin_two, inv_inv] <;> ring)⟩
  have hfine : ∀ i j : Idx, w a i ≠ w a j → Y i j = 0 := by
    intro i j hij
    by_cases hc' : w c i = w c j
    · rcases hcross i j hc' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hOff.1
      · exact hOff.2
      · exact (wallCompactPoint_partner c k.ofConv p q).trans
          ((congrArg (fun t ↦ wallDefiningSign p * wallDefiningSign q * t) hOff.1).trans (mul_zero _))
      · exact (wallCompactPoint_partner c k.ofConv q p).trans
          ((congrArg (fun t ↦ wallDefiningSign q * wallDefiningSign p * t) hOff.2).trans (mul_zero _))
    · exact splitFlagCompactPoint_support c k.ofConv hc'
  have hk := (lemma47SplitCompactPointsEquiv c k.ofConv).property
  have hcommute : Commute Y
      ((symplecticComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement a)).val.map (algebraMap ℂ ℂ)) := by
    exact (wallCompact_commute_iff a Y).mpr hfine
  let b := (lemma47SplitCompactPointsEquiv a).symm ⟨Y, hk.1, hk.2.1, hcommute⟩
  have hb : (lemma47SplitCompactPointsEquiv a b).val = Y :=
    congrArg Subtype.val ((lemma47SplitCompactPointsEquiv a).apply_symm_apply _)
  exact ⟨b, z, wallCircle_mul_cancel circle g (WithConv.toConv (b.comp rFine.toAlgHom)) z
    (splitFlagCompactPoint_fine_eq a c rFine hrFine b k hb)⟩

end WallRoot

end ClassicalFPP.SectionFour
