import ClassicalFPP.SectionFourTrivialPlaneWallLie
import ClassicalFPP.SectionFourTrivialExchangeRadicalCoordinates
import ClassicalFPP.SectionFourTrivialExchangeFibreTrace
import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourPlaneOpposite
import ClassicalFPP.SectionFourTrivialAlgebraicPositiveGradeSwap

/-! The adjoint trace of an actual plane-and-line exchange wall. -/

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (e : Fin 3 ⊕ I ≃ Fin n) (ε : Fin n → Bool) (x y : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Ax" => Fin n ⊕ Fin n
local notation "σ" => exchangeSignedAxes ε
local notation "a" i:arg => e (Sum.inl i)
local notation "u" i:arg => σ (Sum.inl (a i))
local notation "v" i:arg => σ (Sum.inr (a i))
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation "D" => ((p x).comap (l y).incl)
local notation "W" => (LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ⊓
  (l y).toSubmodule)
local notation:max "C" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x

private theorem planeLineWall_planeIndex_cases (i : Fin 3) (hi : i ≠ 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp_all

/-- With the line above the plane in the fine grading, the lower
rectangular parabolic is the restriction of the fine parabolic. -/
theorem lemma47PlaneLineWall_parabolic_mem (hc : ∀ i j : Fin 3, w y (u i) = w y (u j))
    (q t : ℝ) (hqt : t < q) (hx : ∀ i : Fin 3, w x (u i) = if i = 2 then q else t)
    (Y : planeParabolic) : lemma47PlaneLineWallLie e ε y hc Y.val ∈ D := by
  change J Y.val ∈ p x
  apply signedExchangeSymplecticLieBlock_mem_parabolic e ε x Y.val
  intro i j hij
  rw [hx i, hx j] at hij
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp only [hi, hj, if_true, if_false] at hij
  · exact (lt_irrefl _ hij).elim
  · exact (lt_asymm hij hqt).elim
  · rcases planeLineWall_planeIndex_cases i hi with rfl | rfl <;> subst j
    · exact Y.property.1
    · exact Y.property.2
  · exact (lt_irrefl _ hij).elim

/-- With the order reversed, the upper rectangular parabolic is the
restriction of the fine parabolic. -/
theorem lemma47PlaneLineWall_oppositeParabolic_mem (hc : ∀ i j : Fin 3, w y (u i) = w y (u j))
    (q t : ℝ) (hqt : q < t) (hx : ∀ i : Fin 3, w x (u i) = if i = 2 then q else t)
    (Y : oppositePlaneParabolic) : lemma47PlaneLineWallLie e ε y hc Y.val ∈ D := by
  change J Y.val ∈ p x
  apply signedExchangeSymplecticLieBlock_mem_parabolic e ε x Y.val
  intro i j hij
  rw [hx i, hx j] at hij
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp only [hi, hj, if_true, if_false] at hij
  · exact (lt_irrefl _ hij).elim
  · have hY := (mem_oppositePlaneParabolic_iff Y.val).mp Y.property
    rcases planeLineWall_planeIndex_cases j hj with rfl | rfl <;> subst i
    · exact hY.1
    · exact hY.2
  · exact (lt_asymm hij hqt).elim
  · exact (lt_irrefl _ hij).elim

local notation "lo" => (fun i j : Fin 3 ↦ i = 2 ∧ j ≠ 2)
local notation "hi" => (fun i j : Fin 3 ↦ j = 2 ∧ i ≠ 2)
local notation:max "RootSupport" S:arg i:arg j:arg => (∃ source target : Fin 3, S source target ∧
  ((i = .inl (a source) ∧ j = .inl (a target)) ∨ (i = .inr (a target) ∧ j = .inr (a source))))

/-- For adjacent positive plane and line grades, the common wall has
exactly the lower rectangle on the source side and exactly the upper
rectangle on the opposite side. -/
theorem exists_lemma47PlaneLineWall_gradings {q t : ℝ} (ht : 0 < t) (htq : t < q)
    (hplane : ∀ i : Ax, w x i = t ↔ ∃ j : Fin 3, j ≠ 2 ∧ i = u j)
    (hline : ∀ i : Ax, w x i = q ↔ i = u (2 : Fin 3))
    (hadj : ∀ i : Ax, t ≤ w x i → w x i ≤ q → w x i = t ∨ w x i = q) :
    ∃ x' y' : Fin n → ℝ,
      (∀ i j : Fin 3, w y' (u i) = w y' (u j)) ∧
      (∀ i j : Ax, w y' i < w y' j → w x i < w x j ∧ w x' i < w x' j) ∧
      (∀ i j : Ax, w x' i = w x' j ↔ w x i = w x j) ∧
      (∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y' (σ i) = w y' (σ j)) ↔ RootSupport lo i j) ∧
      ∀ i j : Ax, (w x' (σ j) < w x' (σ i) ∧ w y' (σ i) = w y' (σ j)) ↔ RootSupport hi i j := by
  obtain ⟨x', y', hmerge, hmono, heq, hrev, hlost⟩ :=
    exists_algebraic_adjacentPositiveGradeSwap x ht htq hadj
  have hpos (i : Fin 3) : w x (u i) = t ∨ w x (u i) = q := by
    by_cases h : i = 2
    · subst i
      exact Or.inr ((hline _).mpr rfl)
    · exact Or.inl ((hplane _).mpr ⟨i, h, rfl⟩)
  let opp : Ax → Ax := Sum.elim Sum.inr Sum.inl
  have hneg (z : Ax) : w x (σ (opp z)) = -w x (σ z) := by
    rcases z with z | z <;> cases h : ε z <;>
      simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, opp, h]
  have hinv (z : Ax) : opp (opp z) = z := by cases z <;> rfl
  have hOpp (z z₀ : Ax) : opp z = z₀ ↔ z = opp z₀ := by
    constructor <;> intro h
    · rw [← h, hinv]
    · rw [h, hinv]
  have h₁ (z : Ax) : w x (σ z) = t ↔ ∃ j : Fin 3, j ≠ 2 ∧ z = .inl (a j) := by
    rw [hplane]
    simp only [(σ).injective.eq_iff]
  have h₂ (z : Ax) : w x (σ z) = q ↔ z = .inl (a (2 : Fin 3)) := by
    rw [hline, (σ).injective.eq_iff]
  have h₃ (z : Ax) : w x (σ z) = -t ↔ ∃ j : Fin 3, j ≠ 2 ∧ z = .inr (a j) := by
    rw [← neg_eq_iff_eq_neg, ← hneg z, h₁]
    simp only [hOpp, opp, Sum.elim_inl]
  have h₄ (z : Ax) : w x (σ z) = -q ↔ z = .inr (a (2 : Fin 3)) := by
    rw [← neg_eq_iff_eq_neg, ← hneg z, h₂, hOpp]
    rfl
  have hs (i j : Ax) : (w x (σ j) < w x (σ i) ∧ w y' (σ i) = w y' (σ j)) ↔ RootSupport lo i j := by
    rw [eq_comm («a» := w y' (σ i)), hlost, h₁, h₂, h₃, h₄]
    constructor
    · rintro (⟨⟨coordinate, hp, hpj⟩, hpi⟩ | ⟨hpj, ⟨coordinate, hp, hpi⟩⟩)
      · exact ⟨2, coordinate, ⟨rfl, hp⟩, Or.inl ⟨hpi, hpj⟩⟩
      · exact ⟨2, coordinate, ⟨rfl, hp⟩, Or.inr ⟨hpi, hpj⟩⟩
    · rintro ⟨row, k, ⟨rfl, hk⟩, h | h⟩
      · exact Or.inl ⟨⟨k, hk, h.2⟩, h.1⟩
      · exact Or.inr ⟨h.2, ⟨k, hk, h.1⟩⟩
  refine ⟨x', y', fun i j ↦ (hmerge _ (hpos i)).trans (hmerge _ (hpos j)).symm, hmono, heq, hs, ?_⟩
  intro i j
  have hr : (w x' (σ j) < w x' (σ i) ∧ w y' (σ i) = w y' (σ j)) ↔
      (w x (σ i) < w x (σ j) ∧ w y' (σ j) = w y' (σ i)) := by
    constructor
    · rintro ⟨hlt, hwall⟩
      refine ⟨?_, hwall.symm⟩
      rcases lt_trichotomy (w x (σ i)) (w x (σ j)) with h | h | h
      · exact h
      · exact (hlt.ne ((heq _ _).mpr h).symm).elim
      · have h₀ := (hlost _ _).mp ⟨h, hwall.symm⟩
        exact (lt_asymm hlt ((hrev _ _).mpr h₀).2).elim
    · rintro ⟨hlt, hwall⟩
      exact ⟨((hrev _ _).mpr ((hlost _ _).mp ⟨hlt, hwall.symm⟩)).2, hwall.symm⟩
  rw [hr, hs j i]
  constructor <;> rintro ⟨row, column, hp, hpq | hpq⟩
  all_goals first | exact ⟨column, row, hp, Or.inl ⟨hpq.2, hpq.1⟩⟩ | exact ⟨column, row, hp, Or.inr ⟨hpq.2, hpq.1⟩⟩
private theorem planeLine_lower_support (z : Fin 2 → ℂ) (i j : Fin 3)
    (h : nilradicalMap z i j ≠ 0) : lo i j := by
  fin_cases i <;> fin_cases j <;> simp_all [nilradicalMap]

private theorem planeLine_lower_parametrization (Y : Mat) (hY : ∀ i j, Y i j ≠ 0 → lo i j) :
    ∃ z : Fin 2 → ℂ, nilradicalMap z = Y := by
  have hz (i j : Fin 3) (h : ¬lo i j) : Y i j = 0 := by
    by_contra hn
    exact h (hY i j hn)
  refine ⟨![Y 2 0, Y 2 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilradicalMap, hz]

private theorem planeLine_upper_support (z : Fin 2 → ℂ) (i j : Fin 3)
    (h : oppositeNilradicalMap z i j ≠ 0) : hi i j := by
  fin_cases i <;> fin_cases j <;> simp_all [oppositeNilradicalMap_matrix]

private theorem planeLine_upper_parametrization (Y : Mat) (hY : ∀ i j, Y i j ≠ 0 → hi i j) :
    ∃ z : Fin 2 → ℂ, oppositeNilradicalMap z = Y := by
  have hz (i j : Fin 3) (h : ¬hi i j) : Y i j = 0 := by
    by_contra hn
    exact h (hY i j hn)
  refine ⟨![Y 0 2, Y 1 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oppositeNilradicalMap_matrix, hz]

variable (φ : (C y) →ₐc[ℂ] (C x)) (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (C x))
  (hxy : ∀ i j : Fin n ⊕ Fin n, w y i < w y j → w x i < w x j)

local notation "N" => lemma47SplitWallNormalizedData (n := n) x y φ hφ hBx hxy

/-- The half-density on the actual lower rectangular wall is the half
adjoint trace of the two-dimensional plane nilradical. -/
theorem lemma47PlaneLineWall_halfDensity
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔ RootSupport lo i j)
    (Y : planeParabolic) (X : D) (hX : X.val.val = J Y.val) :
    (N).halfDensity.differential X = parabolicHalfTrace planeNilradicalAdjoint Y := by
  let E := signedExchangeRadicalCoordinates e ε x y lo hwall nilradicalMap nilradicalMap_injective
    planeLine_lower_support planeLine_lower_parametrization
  apply lemma47SplitWall_halfDensity_of_radicalCoordinates x y φ hφ hBx hxy X E
    (planeNilradicalAdjoint Y)
  intro z
  change J (nilradicalMap (planeNilradicalAdjoint Y z)) = ⁅X.val.val, J (nilradicalMap z)⁆
  rw [hX, ← (J).map_lie]
  exact congrArg J (planeNilradicalAdjoint_intertwines Y z).symm

/-- The opposite half-density is obtained from the actual upper
rectangular radical. -/
theorem lemma47PlaneLineWall_oppositeHalfDensity
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔ RootSupport hi i j)
    (Y : oppositePlaneParabolic) (X : D) (hX : X.val.val = J Y.val) :
    (N).halfDensity.differential X = parabolicHalfTrace oppositePlaneNilradicalAdjoint Y := by
  let E := signedExchangeRadicalCoordinates e ε x y hi hwall oppositeNilradicalMap
    oppositeNilradicalMap_injective planeLine_upper_support planeLine_upper_parametrization
  apply lemma47SplitWall_halfDensity_of_radicalCoordinates x y φ hφ hBx hxy X E
    (oppositePlaneNilradicalAdjoint Y)
  intro z
  change J (oppositeNilradicalMap (oppositePlaneNilradicalAdjoint Y z)) = ⁅X.val.val, J (oppositeNilradicalMap z)⁆
  rw [hX, ← (J).map_lie]
  exact congrArg J (oppositePlaneNilradicalAdjoint_intertwines Y z).symm

section Parameters

open scoped BigOperators

/-- The differential of the two active determinants in the actual
fine parabolic is the plane trace and the line entry. -/
theorem lemma47PlaneLineWall_parameterDifferential
    {B : Type} [Fintype B] (c : B → ℝ) (hc : ∀ b, 0 < c b) (hcInj : Function.Injective c)
    (ν : B → ℂ) (P L : B)
    (hx : ∀ i : Fin 3, w x (u i) = if i = 2 then c L else c P)
    (Y : Mat) (X : p x) (hX : X.val = J Y) :
    (lemma47SplitDeterminantParameters x c ν).differential X =
      ν P * (Y 0 0 + Y 1 1) + ν L * Y 2 2 := by
  classical
  have hpos (i : Fin 3) : 0 < w x (u i) := by
    rw [hx]
    split_ifs <;> exact hc _
  let X₀ : p x := ⟨J Y, hX ▸ X.property⟩
  have h₀ : X = X₀ := Subtype.ext hX
  rw [h₀, signedExchange_detParameter e ε x Y X₀.property hpos c hc ν]
  simp [Fin.sum_univ_succ, hx, hcInj.eq_iff, mul_add, add_assoc]

section Evaluation

variable (hc : ∀ i j : Fin 3,
  w y (exchangeSignedAxes ε (Sum.inl (e (Sum.inl i)))) =
    w y (exchangeSignedAxes ε (Sum.inl (e (Sum.inl j)))))

local notation "wallLie" => lemma47PlaneLineWallLie e ε y hc
local notation "Q" => lemma47SplitLeviPair y
local notation "L" => lemma47SplitLeviPair x

variable {B : Type} [Fintype B] (c : B → ℝ) (hcPos : ∀ b, 0 < c b) (hcInj : Function.Injective c)
  (ν : B → ℂ) (p₀ ℓ₀ : B)
  (hx : ∀ i : Fin 3, w x (exchangeSignedAxes ε (Sum.inl (e (Sum.inl i)))) =
    if i = 2 then c ℓ₀ else c p₀)
  (Z : Representations.{0} (lemma47SplitLeviPair x)) (d : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V)

local notation "χ" => (lemma47SplitDeterminantParameters x c ν).pullbackAlong
  (lemma47SplitWallParabolicInclusion x y) (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
  (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx)
local notation "hQ" => lemma47SplitWallLevi_preservesBracket y
local notation "Std" => ((N).parameterFunctor χ hQ).obj Z
local notation "ev" => (N).parameterEvaluation hQ χ Z

set_option maxHeartbeats 450000 in
include hcPos hcInj in
/-- Evaluation on the original lower rectangular wall is the normalized
plane inducing action once the actual Levi action has been expressed in
its two-dimensional block coordinates. -/
theorem lemma47PlaneLineWall_parameterEvaluation
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔ RootSupport lo i j)
    (hq : c p₀ < c ℓ₀)
    (hd : ∀ (Y : planeParabolic) z, Z.action
      ((N).parabolicData.projection ⟨wallLie Y.val, lemma47PlaneLineWall_parabolic_mem e ε x y hc _ _ hq hx Y⟩) z =
        d (planeBlock Y) z) :
    let S := (Std)
    let evaluation := ev
    ∀ (Y : planeParabolic) (z : S.V),
      evaluation (S.action (wallLie Y.val) z) =
        normalizedPlaneInducingAction d (ν ℓ₀) (ν p₀) Y (evaluation z) := by
  intro S evaluation Y z
  let X : D := ⟨wallLie Y.val, lemma47PlaneLineWall_parabolic_mem e ε x y hc _ _ hq hx Y⟩
  have hEval := (N).parameterEvaluation_action hQ χ Z X z
  have hDensity : (N).halfDensity.differential X = parabolicHalfTrace planeNilradicalAdjoint Y :=
    lemma47PlaneLineWall_halfDensity e ε x y φ hφ hBx hxy hwall Y X rfl
  have hCharacter : (χ).differential X = ν p₀ * planeDeterminantCharacter Y + ν ℓ₀ * planeLine Y :=
    lemma47PlaneLineWall_parameterDifferential e ε x c hcPos hcInj ν p₀ ℓ₀ hx Y.val
      (lemma47SplitWallParabolicInclusion x y X) rfl
  let coefficient := ν p₀ * planeDeterminantCharacter Y + ν ℓ₀ * planeLine Y
  have hNorm : (N).halfDensity.differential X + (χ).differential X =
      coefficient + parabolicHalfTrace planeNilradicalAdjoint Y :=
    (congrArg₂ (· + ·) hDensity hCharacter).trans (add_comm _ _)
  exact hEval.trans (congrArg₂ (· + ·) (hd Y (evaluation z))
    (congrArg (fun scalar : ℂ ↦ scalar • evaluation z) hNorm))

set_option maxHeartbeats 450000 in
include hcPos hcInj in
/-- The opposite normalized action uses the same determinant characters
and the half trace of the upper rectangular radical. -/
theorem lemma47PlaneLineWall_oppositeParameterEvaluation
    (hwall : ∀ i j : Ax, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔ RootSupport hi i j)
    (hq : c ℓ₀ < c p₀)
    (hd : ∀ (Y : oppositePlaneParabolic) z, Z.action
      ((N).parabolicData.projection ⟨wallLie Y.val, lemma47PlaneLineWall_oppositeParabolic_mem e ε x y hc _ _ hq hx Y⟩) z =
        d (oppositePlaneBlock Y) z) :
    let S := (Std)
    let evaluation := ev
    ∀ (Y : oppositePlaneParabolic) (z : S.V),
      evaluation (S.action (wallLie Y.val) z) =
        normalizedOppositePlaneInducingAction d (ν ℓ₀) (ν p₀) Y (evaluation z) := by
  intro S evaluation Y z
  let X : D := ⟨wallLie Y.val, lemma47PlaneLineWall_oppositeParabolic_mem e ε x y hc _ _ hq hx Y⟩
  have hEval := (N).parameterEvaluation_action hQ χ Z X z
  have hDensity : (N).halfDensity.differential X = parabolicHalfTrace oppositePlaneNilradicalAdjoint Y :=
    lemma47PlaneLineWall_oppositeHalfDensity e ε x y φ hφ hBx hxy hwall Y X rfl
  have ht : Y.val 0 0 + Y.val 1 1 = oppositePlaneDeterminantCharacter Y := by
    change _ = -(-Y.val 0 0 + -Y.val 1 1)
    ring
  have hℓ : Y.val 2 2 = oppositePlaneLine Y := by
    change _ = -(-Y.val 2 2)
    rw [neg_neg]
  have hRaw :
      (χ).differential X = ν p₀ * (Y.val 0 0 + Y.val 1 1) + ν ℓ₀ * Y.val 2 2 :=
    lemma47PlaneLineWall_parameterDifferential e ε x c hcPos hcInj ν p₀ ℓ₀ hx Y.val
      (lemma47SplitWallParabolicInclusion x y X) rfl
  let coefficient := ν p₀ * oppositePlaneDeterminantCharacter Y + ν ℓ₀ * oppositePlaneLine Y
  have hCharacter : (χ).differential X = coefficient :=
    hRaw.trans (congrArg₂ (fun planeValue lineValue ↦ ν p₀ * planeValue + ν ℓ₀ * lineValue) ht hℓ)
  have hNorm : (N).halfDensity.differential X + (χ).differential X =
      coefficient + parabolicHalfTrace oppositePlaneNilradicalAdjoint Y :=
    (congrArg₂ (· + ·) hDensity hCharacter).trans (add_comm _ _)
  exact hEval.trans (congrArg₂ (· + ·) (hd Y (evaluation z))
    (congrArg (fun scalar : ℂ ↦ scalar • evaluation z) hNorm))

end Evaluation
end Parameters
end ClassicalFPP.SectionFour
