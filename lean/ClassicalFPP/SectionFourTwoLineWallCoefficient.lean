import ClassicalFPP.SectionFourPlaneSignedNormalization
import ClassicalFPP.NestedBlockFlag
import ClassicalFPP.SectionFourSplitFlagFibreAction
import ClassicalFPP.SectionFourTwoLineWallHaar
import ClassicalFPP.RealMatrixDetSign

/-! Actions of the untwisted inducing factors on the two-line coroot. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Scheme
open Langlands.AlgebraicGeometry
open Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open ClassicalFPP.MatrixNormalization
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

private local instance wallFactorGroup (Q : Grp (Over Base)) : GrpObj (Q.X.left.asOver Base) :=
  Q.grp


section CoefficientProjection

variable {n : ℕ} {x : Fin n → ℝ} (T : SplitFlagSmoothScheme x)
  {G₀ : Type*} [Group G₀]
  {K L : Type*} {A : K → Type} {B : L → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
  [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]

local notation "P" => (pt ⟶ ((T.parabolic : Grp (Over Base)).X))

/-- The untwisted inducing factors use the residual symplectic projection,
the full plane projections and the prescribed determinant-sign powers on
the parity lines. -/
def SplitFlagSmoothScheme.untwistedFactorProjection
    (r : P →* G₀) (a : K → ℝ) (b : ∀ k, A k ≃ lemma47SplitFibre x (a k))
    (c : L → ℝ) (e : ∀ l, B l ≃ lemma47SplitFibre x (c l)) (parity : L → ℕ) :
    P →* G₀ × (∀ k, Matrix.GeneralLinearGroup (A k) ℝ) × (L → ℂˣ) :=
  r.prod ((MonoidHom.pi (fun k ↦ T.fibreRealProjection (b k))).prod
    (MonoidHom.pi (fun l ↦ (detSignCharacter.comp (T.fibreRealProjection (e l))) ^ parity l)))

end CoefficientProjection

section Wall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q)
  (x : Fin n → ℝ) (T : SplitFlagSmoothScheme x)

local notation "s" => lemma47SplitAxis I e d
local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "u" => realSplitTwoLineWallSignedAxis I e d p q hpq f
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "γ" => realSplitTwoLineWallDiagonalCurve I e d p q hpq hd hpqval he f x
local notation "cₜ" => fun t ↦ T.parabolicRealEquiv.symm (γ t)

omit [Fintype Z] [DecidableEq Z] [Fintype J] [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] in
/-- If the signed active axes have positive grades, a nonnegative
eigenspace of a different grade contains neither active coordinate pair. -/
private theorem twoLineWall_base_ne_on_other_grade
    {a : ℝ} (ha : 0 ≤ a) (hactive : ∀ k : Fin 2, 0 < w x (u k))
    (hother : ∀ k : Fin 2, a ≠ w x (u k))
    (i : lemma47SplitFibre x a) (k : Fin 2) :
    Sum.elim id id i.val ≠ ax k := by
  intro hi
  have hg : w x i.val = a := i.property
  have hpos := hactive k
  have hdiff := hother k
  rcases h : i.val with j | j
  · rw [h] at hi hg
    change j = ax k at hi
    change x j = a at hg
    by_cases hs : s (ax k) < 0
    · simp only [realSplitTwoLineWallSignedAxis, if_pos hs] at hpos
      change 0 < -x (ax k) at hpos
      rw [hi] at hg
      linarith
    · apply hdiff
      rw [realSplitTwoLineWallSignedAxis, if_neg hs]
      change a = x (ax k)
      simpa only [hi] using hg.symm
  · rw [h] at hi hg
    change j = ax k at hi
    change -x j = a at hg
    by_cases hs : s (ax k) < 0
    · apply hdiff
      rw [realSplitTwoLineWallSignedAxis, if_pos hs]
      change a = -x (ax k)
      simpa only [hi] using hg.symm
    · simp only [realSplitTwoLineWallSignedAxis, if_neg hs] at hpos
      change 0 < x (ax k) at hpos
      rw [hi] at hg
      linarith

/-- Every nonnegative spectator block of the actual refined Levi is fixed
by the positive coroot. This includes the zero eigenspace. -/
theorem realSplitTwoLineWall_fibreRealProjection_eq_one
    {a : ℝ} {A : Type} [Fintype A] [DecidableEq A] (b : A ≃ lemma47SplitFibre x a)
    (ha : 0 ≤ a) (hactive : ∀ k : Fin 2, 0 < w x (u k))
    (hother : ∀ k : Fin 2, a ≠ w x (u k)) (t : ℝ) :
    T.fibreRealProjection b (cₜ t) = 1 := by
  let E : A ↪ (Fin n ⊕ Fin n) := b.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  apply Units.ext
  rw [T.fibreRealProjection_matrix, T.parabolicRealEquiv.apply_symm_apply, Units.val_one]
  change (γ t).val.val.submatrix E E = 1
  refine realSplitTwoLineWallDiagonalCurve_submatrix_eq_one
    I e d p q hpq hd hpqval he f x E ?_ t
  intro i k
  change Sum.elim id id (b i).val ≠ ax k
  exact twoLineWall_base_ne_on_other_grade I e d p q hpq f x ha hactive hother (b i) k

/-- Every prescribed power of the determinant-sign character is trivial
on the positive coroot, including on the two active lines. -/
theorem realSplitTwoLineWall_fibreRealProjection_detSign_pow
    {a : ℝ} {A : Type} [Fintype A] [DecidableEq A] (b : A ≃ lemma47SplitFibre x a)
    (r : ℕ) (t : ℝ) :
    detSignCharacter (T.fibreRealProjection b (cₜ t)) ^ r = 1 := by
  let E : A ↪ (Fin n ⊕ Fin n) := b.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hdet : 0 < (T.fibreRealProjection b (cₜ t)).val.det := by
    rw [T.fibreRealProjection_matrix, T.parabolicRealEquiv.apply_symm_apply]
    exact realSplitTwoLineWallDiagonalCurve_submatrix_det_pos
      I e d p q hpq hd hpqval he f x E t
  have h : detSignCharacter (T.fibreRealProjection b (cₜ t)) = 1 := by
    apply Units.ext
    rw [detSignCharacter_apply, sign_pos hdet]
    rfl
  rw [h, one_pow]


/-- All the factors of the untwisted inducing projection send the positive
coroot to the identity. The residual projection is the projection to the
zero eigenspace in its faithful defining representation. -/
theorem realSplitTwoLineWall_untwistedFactorProjection_eq_one
    {G₀ : Type*} {C : Type} [Group G₀] [Fintype C] [DecidableEq C]
    (r : (pt ⟶ ((T.parabolic : Grp (Over Base)).X)) →* G₀)
    (r₀ : G₀ →* Matrix.GeneralLinearGroup C ℝ)
    (hr₀ : Function.Injective r₀) (b₀ : C ≃ lemma47SplitFibre x 0)
    (hr : r₀.comp r = T.fibreRealProjection b₀)
    {K L : Type*} {A : K → Type} {B : L → Type}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    (a : K → ℝ) (b : ∀ k, A k ≃ lemma47SplitFibre x (a k))
    (c : L → ℝ) (b' : ∀ l, B l ≃ lemma47SplitFibre x (c l)) (parity : L → ℕ)
    (hactive : ∀ j : Fin 2, 0 < w x (u j))
    (ha : ∀ k, 0 ≤ a k) (hother : ∀ k (j : Fin 2), a k ≠ w x (u j))
    (t : ℝ) :
    T.untwistedFactorProjection r a b c b' parity (cₜ t) = 1 := by
  apply Prod.ext
  · change r (cₜ t) = 1
    apply hr₀
    rw [map_one]
    change (r₀.comp r) (cₜ t) = 1
    rw [hr]
    exact realSplitTwoLineWall_fibreRealProjection_eq_one I e d p q hpq hd hpqval he
      f x T b₀ le_rfl hactive (fun j ↦ (hactive j).ne) t
  · apply Prod.ext
    · funext k
      exact realSplitTwoLineWall_fibreRealProjection_eq_one I e d p q hpq hd hpqval he
        f x T (b k) (ha k) hactive (hother k) t
    · funext l
      exact realSplitTwoLineWall_fibreRealProjection_detSign_pow I e d p q hpq hd hpqval he
        f x T (b' l) (parity l) t

end Wall

section ResidualProjection

variable {n m : ℕ} {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j)
  (f : Z ≃ Fin m) (he : Function.Injective d) (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "B₀" => (Equiv.sumCongr f f).symm.trans (lemma47ZeroSplitFibreEquiv I e d hd)

/-- The defining representation of the original residual real symplectic
group induces the general linear projection to the zero eigenspace. -/
theorem SplitFlagSmoothScheme.residualRealProjection_toGL :
    let r₀ := ((Matrix.symplecticGroup (Fin m) ℝ).subtype.toHomUnits).comp
      (symplecticMatrixPointEquiv ℝ ℝ m).toMonoidHom
    Function.Injective r₀ ∧
      r₀.comp (T.residualRealProjection I e d hd f he) = T.fibreRealProjection B₀ := by
  intro r₀
  constructor
  · intro g h hh
    apply (symplecticMatrixPointEquiv ℝ ℝ m).injective
    apply Subtype.ext
    exact congrArg Units.val hh
  · ext g : 1
    apply Units.ext
    exact T.residualRealProjection_matrix I e d hd f he g

end ResidualProjection

namespace RealPlane

variable {n : ℕ}

/-- The line and the plane projections of the original finer parabolic
are the diagonal block projections of the active three-dimensional
factor in the specified defining coordinates. -/
theorem splitFlagPlaneLine_leviBlocks (x : Fin n → ℝ) (X : SplitFlagSmoothScheme x)
    {a b : ℝ} (f₁ : Fin 1 ≃ lemma47SplitFibre x a) (f₂ : Fin 2 ≃ lemma47SplitFibre x b)
    (p : symplecticSplitFlagParabolic x) (g : planeRealParabolicGroup)
    (axis : Fin 3 → Fin n ⊕ Fin n)
    (h₁ : ∀ i, (f₁ i).val = axis (planeBlockIndices.symm (.inl i)))
    (h₂ : ∀ i, (f₂ i).val = axis (planeBlockIndices.symm (.inr i)))
    (hm : ∀ i j, p.val.val (axis i) (axis j) = g.val.val i j) :
    X.fibreRealProjection f₁ (X.parabolicRealEquiv.symm p) = (leviBlocks planeBlockIndices g).1 ∧
    X.fibreRealProjection f₂ (X.parabolicRealEquiv.symm p) = (leviBlocks planeBlockIndices g).2 := by
  constructor
  · apply Units.ext
    ext i j
    rw [X.fibreRealProjection_matrix, X.parabolicRealEquiv.apply_symm_apply,
      Matrix.submatrix_apply, h₁, h₁, hm, leviBlocks_fst_apply]
  · apply Units.ext
    ext i j
    rw [X.fibreRealProjection_matrix, X.parabolicRealEquiv.apply_symm_apply,
      Matrix.submatrix_apply, h₂, h₂, hm, leviBlocks_snd_apply]

/-- In the same coordinates, the determinant sign on the original
line fibre is the sign used in the signed plane-and-line coefficient. -/
theorem splitFlagPlaneLine_lineSign (x : Fin n → ℝ) (X : SplitFlagSmoothScheme x)
    {a b : ℝ} (f₁ : Fin 1 ≃ lemma47SplitFibre x a) (f₂ : Fin 2 ≃ lemma47SplitFibre x b)
    (p : symplecticSplitFlagParabolic x) (g : planeRealParabolicGroup)
    (axis : Fin 3 → Fin n ⊕ Fin n)
    (h₁ : ∀ i, (f₁ i).val = axis (planeBlockIndices.symm (.inl i)))
    (h₂ : ∀ i, (f₂ i).val = axis (planeBlockIndices.symm (.inr i)))
    (hm : ∀ i j, p.val.val (axis i) (axis j) = g.val.val i j) :
    detSignCharacter (X.fibreRealProjection f₁ (X.parabolicRealEquiv.symm p)) =
      planeLineDetSign g := by
  rw [(splitFlagPlaneLine_leviBlocks x X f₁ f₂ p g axis h₁ h₂ hm).1]
  rfl

/-- The logarithmic determinant on the original diagonal block is
the logarithmic determinant of its actual general linear projection. -/
theorem splitFlagGradeLogAbsDet_eq_realProjection {A : Type*} [Fintype A] [DecidableEq A]
    (x : Fin n → ℝ) (X : SplitFlagSmoothScheme x) {a : ℝ}
    (f : A ≃ lemma47SplitFibre x a) (p : symplecticSplitFlagParabolic x) :
    (splitFlagGradeLogAbsDet x a p).toAdd =
      (logAbsDet (X.fibreRealProjection f (X.parabolicRealEquiv.symm p))).toAdd := by
  rw [splitFlagGradeLogAbsDet_apply]
  change Real.log _ = Real.log (X.fibreRealProjection f (X.parabolicRealEquiv.symm p)).val.det
  rw [X.fibreRealProjection_matrix, X.parabolicRealEquiv.apply_symm_apply]
  let M : Matrix (lemma47SplitFibre x a) (lemma47SplitFibre x a) ℝ :=
    p.val.val.submatrix Subtype.val Subtype.val
  exact congrArg Real.log (Matrix.det_submatrix_equiv_self f M).symm

/-- The exponents of the actual plane-and-line coefficient agree with
the two diagonal-block determinant characters. -/
theorem splitFlagPlaneLine_parameterCharacter (x : Fin n → ℝ) (X : SplitFlagSmoothScheme x)
    {a b : ℝ} (f₁ : Fin 1 ≃ lemma47SplitFibre x a) (f₂ : Fin 2 ≃ lemma47SplitFibre x b)
    (p : symplecticSplitFlagParabolic x) (g : planeRealParabolicGroup)
    (axis : Fin 3 → Fin n ⊕ Fin n)
    (h₁ : ∀ i, (f₁ i).val = axis (planeBlockIndices.symm (.inl i)))
    (h₂ : ∀ i, (f₂ i).val = axis (planeBlockIndices.symm (.inr i)))
    (hm : ∀ i j, p.val.val (axis i) (axis j) = g.val.val i j)
    (u t : ℂ) :
    splitFlagParameterCharacter x ![a,b] ![u,t] p =
      NormalizedParabolic.parameterCharacter (blockLog planeBlockIndices)
        (planeExponentFunctional u t) g := by
  obtain ⟨hL, hP⟩ := splitFlagPlaneLine_leviBlocks x X f₁ f₂ p g axis h₁ h₂ hm
  have hA : (splitFlagGradeLogAbsDet x a p).toAdd = (blockLog planeBlockIndices g).toAdd.1 := by
    rw [splitFlagGradeLogAbsDet_eq_realProjection x X f₁ p, hL]
    rfl
  have hB : (splitFlagGradeLogAbsDet x b p).toAdd = (blockLog planeBlockIndices g).toAdd.2 := by
    rw [splitFlagGradeLogAbsDet_eq_realProjection x X f₂ p, hP]
    rfl
  apply Units.ext
  rw [splitFlagParameterCharacter_apply, NormalizedParabolic.parameterCharacter_apply,
    Fin.sum_univ_two, planeExponentFunctional_apply]
  change Complex.exp (u * (splitFlagGradeLogAbsDet x a p).toAdd +
    t * (splitFlagGradeLogAbsDet x b p).toAdd) = _
  rw [hA, hB]

end RealPlane

end ClassicalFPP.SectionFour
