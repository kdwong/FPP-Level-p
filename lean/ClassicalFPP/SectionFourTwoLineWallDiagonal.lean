import ClassicalFPP.SectionFourTwoLineWallRadical
import ClassicalFPP.SectionFourTwoLineBruhatCharacter
import ClassicalFPP.SectionFourTrivialDeterminantComparison
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalMultiplication

/-! The positive diagonal of the active two-line group in the defining
representation of the original symplectic group. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

section Coarse

variable {Z J L : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (φ : J → Option L) (e : Z ⊕ Sigma I ≃ Fin n)

local notation "Z₀" => splitCoarseResidual (Z := Z) I φ
local notation "B" => splitCoarseBlock I φ
local notation "E" => ((splitCoarseAxisEquiv I φ).trans e)

/-- The product of positive diagonals acts on the signed defining axes
with the prescribed exponents and their negatives. -/
theorem realSplitCoarseLeviEquiv_exp_diagonal
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ)
    (hx : ∀ z : Z₀, x (E (.inl z)) = 0)
    (hg : ∀ j, (g j).val = Matrix.diagonal (fun u ↦ Real.exp (x (E (.inr ⟨j, u⟩))))) :
    (realSplitCoarseLeviEquiv I φ e d hd he (1, g)).val.val =
      Matrix.diagonal (fun i ↦ Real.exp (swt x i)) := by
  classical
  let M := (lemma47SplitLeviEquiv B d hd he ((1 : Matrix.symplecticGroup Z₀ ℝ), g)).val.val
  let f := Equiv.sumCongr E E
  let c := Equiv.sumSumSumComm Z₀ (Sigma B) Z₀ (Sigma B)
  have hi (j : L) : ((g j)⁻¹).val.transpose =
      Matrix.diagonal (fun u ↦ Real.exp (-x (E (.inr ⟨j, u⟩)))) := by
    let D := Matrix.diagonal (fun u : B j ↦ Real.exp (-x (E (.inr ⟨j, u⟩))))
    have hD : (g j).val * D = 1 := by
      rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext u
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h : ((g j)⁻¹).val = D := by
      calc
        _ = ((g j)⁻¹).val * ((g j).val * D) := by rw [hD, mul_one]
        _ = D := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [h, show D.transpose = D from Matrix.diagonal_transpose _]
  have hm : Matrix.reindex c c M = Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
        (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))) :=
    lemma47SplitLeviEquiv_matrix B d hd he (1 : Matrix.symplecticGroup Z₀ ℝ) g
  change Matrix.reindex f f M = _
  apply Matrix.ext
  intro i j
  obtain ⟨u,rfl⟩ := f.surjective i
  obtain ⟨v,rfl⟩ := f.surjective j
  have h := congrArg (fun D ↦ D (c u) (c v)) hm
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h ⊢
  rw [h]
  simp_rw [hg, hi, Matrix.blockDiagonal'_diagonal]
  rw [← Matrix.diagonal_one, Matrix.fromBlocks_diagonal, Matrix.fromBlocks_diagonal]
  by_cases huv : u = v
  · subst v
    simp only [Matrix.diagonal_apply_eq]
    rcases u with (u | u) | (u | u)
    · change 1 = Real.exp (x (E (.inl u)))
      rw [hx, Real.exp_zero]
    · rfl
    · change 1 = Real.exp (-x (E (.inl u)))
      rw [hx, neg_zero, Real.exp_zero]
    · rfl
  · have hc : c u ≠ c v := fun q ↦ huv (c.injective q)
    have hf : f u ≠ f v := fun q ↦ huv (f.injective q)
    simp only [Matrix.diagonal_apply, if_neg hc, if_neg hf]

end Coarse

/-- Compact changes of sign reverse the logarithmic coordinates of
the corresponding positive diagonals. -/
theorem splitFlagSignChange_conj_exp_diagonals
    {A : Type} [Fintype A] [DecidableEq A] (ε : A → Bool) (x : A → ℝ) :
    let q := splitFlagSignChange ε
    q.val * Matrix.diagonal (fun i ↦ Real.exp (swt x i)) * q⁻¹.val =
      Matrix.diagonal (fun i ↦ Real.exp (swt (fun j ↦ if ε j then -x j else x j) i)) := by
  intro q
  let a := swt x
  let b := swt (fun j ↦ if ε j then -x j else x j)
  have h := splitFlagSignChange_diagonal ε x
  change q.val * Matrix.diagonal a = Matrix.diagonal b * q.val at h
  have he : q.val * Matrix.diagonal (fun i ↦ Real.exp (a i)) =
      Matrix.diagonal (fun i ↦ Real.exp (b i)) * q.val := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hq : q.val i j = 0
    · simp [hq]
    · have hij := congrArg (fun M : Matrix (A ⊕ A) (A ⊕ A) ℝ ↦ M i j) h
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have hab := mul_left_cancel₀ hq (hij.trans (mul_comm _ _))
      rw [hab, mul_comm]
  have hq : q.val * q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel q)
  change q.val * Matrix.diagonal (fun i ↦ Real.exp (a i)) * q⁻¹.val =
    Matrix.diagonal (fun i ↦ Real.exp (b i))
  rw [he, mul_assoc, hq, mul_one]

section Wall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q)

local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "J₁" => (⟨p, hpq⟩ : L)
local notation "B" => splitCoarseBlock I C
local notation "E" => ((splitCoarseAxisEquiv I C).trans e)
local notation "S" => lemma47SplitAxis I e d
local notation "ε" => (fun i ↦ decide (S i < 0))
local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "Φ" => realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f

omit [Fintype Z] [DecidableEq Z] [Fintype J] [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] in
/-- The two active defining axes are distinct. -/
theorem realSplitTwoLineWallAxes_injective :
    Function.Injective (ax) := by
  intro i j h
  have h' := (Equiv.injective E) h
  have h'' := Sum.inr.inj h'
  have h''' := eq_of_heq (Sigma.mk.inj_iff.mp h'').2
  exact f.injective ((splitExchangeWallActiveBlockEquiv I p q hpq).symm.injective h''')

/-- The logarithmic coordinates of the active coroot in the original
signed symplectic axes. -/
def realSplitTwoLineWallCoroot (i : Fin n) : ℝ :=
  let u : ℝ := if i = ax 0 then 1 else if i = ax 1 then -1 else 0
  if ε i then -u else u

/-- The embedded positive split torus is the diagonal exponential of the
signed coroot in the original defining representation. -/
theorem realSplitTwoLineWallRoot_diagonal_matrix (t : ℝ) :
    (Φ (sl2Diagonal t)).val = Matrix.diagonal
      (fun i ↦ Real.exp (swt (fun j ↦ t * realSplitTwoLineWallCoroot I e d p q hpq f j) i)) := by
  let u (i : Fin n) : ℝ := if i = ax 0 then t else if i = ax 1 then -t else 0
  let z (i : Fin n) := t * realSplitTwoLineWallCoroot I e d p q hpq f i
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom (Matrix.SpecialLinearGroup.toGL (sl2Diagonal t))
  let M := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, Pi.mulSingle J₁ A)
  have h0 (i : splitCoarseResidual (Z := Z) I C) : u (E (.inl i)) = 0 := by
    have hn (k : Fin 2) : E (.inl i) ≠ ax k := by
      intro h
      exact Sum.inl_ne_inr ((Equiv.injective E) h)
    simp only [u, if_neg (hn 0), if_neg (hn 1)]
  have hne : ax 1 ≠ ax 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0)
    (realSplitTwoLineWallAxes_injective I e p q hpq f h)
  have hu0 : u (ax 0) = t := by simp [u]
  have hu1 : u (ax 1) = -t := by simp [u, hne]
  have hM : M.val.val = Matrix.diagonal (fun i ↦ Real.exp (swt u i)) := by
    apply realSplitCoarseLeviEquiv_exp_diagonal I C e _ _ _ u _ h0
    intro j
    by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same]
      change Matrix.reindex g g (sl2Diagonal t).val = _
      rw [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']
      have ht : (!![Real.exp t, 0; 0, (Real.exp t)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal (fun i : Fin 2 ↦ Real.exp (u (ax i))) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hu0, hu1, Real.exp_neg]
      rw [ht, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      change Real.exp (u (E (.inr ⟨J₁, g (g.symm i)⟩))) =
        Real.exp (u (E (.inr ⟨J₁, i⟩)))
      rw [Equiv.apply_symm_apply]
    · rw [Pi.mulSingle_eq_of_ne hj, Units.val_one, ← Matrix.diagonal_one]
      congr 1
      funext i
      have hn (k : Fin 2) : E (.inr ⟨j,i⟩) ≠ ax k := by
        intro h
        exact hj (congrArg Sigma.fst (Sum.inr.inj ((Equiv.injective E) h)))
      change 1 = Real.exp (u (E (.inr ⟨j, i⟩)))
      have hzero : u (E (.inr ⟨j, i⟩)) = 0 := by
        simp only [u, if_neg (hn 0), if_neg (hn 1)]
      rw [hzero, Real.exp_zero]
  have hz : (fun i ↦ if ε i then -z i else z i) = u := by
    funext i
    by_cases h : S i < 0 <;>
      simp only [z, realSplitTwoLineWallCoroot, h, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, mul_neg, neg_neg] <;>
      by_cases hp : i = ax 0 <;> by_cases hq : i = ax 1 <;>
      simp only [u, hp, hq, hne, if_true, if_false, mul_one, mul_neg, mul_zero]
  let q₀ := splitFlagSignChange ε
  let X := Φ (sl2Diagonal t)
  have hX : (MulAut.conj q₀ X).val = M.val.val := by
    change ((splitFlagSignChange_leviEquiv S)
      ((splitFlagSignChange_leviEquiv S).symm _)).val.val = M.val.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hconj := splitFlagSignChange_conj_exp_diagonals ε z
  rw [hz] at hconj
  change q₀.val * Matrix.diagonal (fun i ↦ Real.exp (swt z i)) * q₀⁻¹.val = _ at hconj
  change q₀.val * X.val * q₀⁻¹.val = _ at hX
  rw [hM, ← hconj] at hX
  have hl : q₀⁻¹.val * q₀.val = 1 := congrArg Subtype.val (inv_mul_cancel q₀)
  have h := congrArg (fun T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ q₀⁻¹.val * T * q₀.val) hX
  simpa only [← mul_assoc q₀⁻¹.val (q₀.val * _) q₀⁻¹.val, ← mul_assoc q₀⁻¹.val q₀.val,
    hl, one_mul, mul_assoc, mul_one] using h


local notation "D" => realSplitTwoLineWallCoroot I e d p q hpq f

/-- In the defining representation, the positive coroot is the
exponential of its signed diagonal tangent. -/
theorem realSplitTwoLineWallRoot_diagonal_exp (t : ℝ) :
    (Φ (sl2Diagonal t)).val = NormedSpace.exp (t • Matrix.diagonal (swt D)) := by
  have hl : swt (fun j ↦ t * D j) = t • swt D := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (mul_neg t (D i)).symm
  rw [realSplitTwoLineWallRoot_diagonal_matrix, hl, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal, Real.exp_eq_exp_ℝ, Pi.exp_def]

/-- The defining tangent of the embedded positive coroot is the signed
diagonal matrix of its logarithmic coordinates. -/
theorem realSplitTwoLineWallRoot_diagonal_hasDerivAt :
    HasDerivAt (fun t : ℝ ↦ (Φ (sl2Diagonal t)).val)
      (Matrix.diagonal (swt D)) 0 := by
  simpa only [realSplitTwoLineWallRoot_diagonal_exp, zero_smul, NormedSpace.exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const (Matrix.diagonal (swt D)) (0 : ℝ))


variable (x : Fin n → ℝ)

/-- The positive coroot subgroup lies in the split Levi of every refined
flag in the same defining coordinates. -/
def realSplitTwoLineWallLeviDiagonal (t : ℝ) :
    ↥(symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x)) := by
  refine ⟨Φ (sl2Diagonal t), ?_, ?_⟩
  all_goals
    change (Φ (sl2Diagonal t)).val.BlockTriangular _
    rw [realSplitTwoLineWallRoot_diagonal_matrix]
    exact Matrix.blockTriangular_diagonal _

/-- The positive coroot curve in the real refined parabolic. -/
def realSplitTwoLineWallDiagonalCurve (t : ℝ) : symplecticSplitFlagParabolic x :=
  let g := realSplitTwoLineWallLeviDiagonal I e d p q hpq hd hpqval he f x t
  ⟨g.val, g.property.1⟩

local notation "γ" => realSplitTwoLineWallDiagonalCurve I e d p q hpq hd hpqval he f x

theorem realSplitTwoLineWallDiagonalCurve_zero : γ 0 = 1 := by
  apply Subtype.ext
  change Φ (sl2Diagonal 0) = 1
  rw [sl2Diagonal_zero, map_one]

/-- The split Levi retraction is the identity on the positive coroot subgroup. -/
theorem realSplitTwoLineWallDiagonalCurve_retraction (t : ℝ) :
    splitFlagLeviRetraction x (γ t) =
      realSplitTwoLineWallLeviDiagonal I e d p q hpq hd hpqval he f x t :=
  splitFlagLeviRetraction_retraction x _

/-- The curve agrees with the positive diagonal in the refined triangular
embedding whenever the signed grades are weakly decreasing. -/
theorem realSplitTwoLineWallBorel_diagonal_eq_curve
    (horder : let y (i : Fin n) := if ε i then -x i else x i
      y (ax 1) ≤ y (ax 0)) (t : ℝ) :
    realSplitTwoLineWallBorel I e d p q hpq hd hpqval he f x horder
      (twoLineBorelDiagonal t) = γ t := rfl


/-- The log absolute determinant on each real graded quotient has derivative
equal to the sum of the signed coroot coordinates on that quotient. -/
theorem realSplitTwoLineWall_gradeLogAbsDet_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (splitFlagGradeLogAbsDet x a (γ t)).toAdd)
      (∑ i : lemma47SplitFibre x a, swt D i.val) 0 := by
  have hγ : γ 0 = 1 := realSplitTwoLineWallDiagonalCurve_zero I e d p q hpq hd hpqval he f x
  simpa only [Matrix.diagonal_apply_eq] using
    (splitFlagGradeLogAbsDet_hasDerivAt x a γ (Matrix.diagonal (swt D)) hγ
      (realSplitTwoLineWallRoot_diagonal_hasDerivAt I e d p q hpq hd hpqval he f))

/-- The determinant part of the normalized inducing character differentiates
to the exponents paired with the signed coroot on the prescribed quotients. -/
theorem realSplitTwoLineWall_parameterCharacter_hasDerivAt
    {L' : Type} [Fintype L'] (a : L' → ℝ) (z : L' → ℂ) :
    HasDerivAt (fun t : ℝ ↦ (splitFlagParameterCharacter x a z (γ t) : ℂ))
      (∑ j, z j * (∑ i : lemma47SplitFibre x (a j), swt D i.val : ℝ)) 0 := by
  have hγ : γ 0 = 1 := realSplitTwoLineWallDiagonalCurve_zero I e d p q hpq hd hpqval he f x
  have h (j : L') := (realSplitTwoLineWall_gradeLogAbsDet_hasDerivAt
    I e d p q hpq hd hpqval he f x (a j)).ofReal_comp.const_mul (z j)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)).cexp
  have hz : (∑ j, z j * ((splitFlagGradeLogAbsDet x (a j) (γ 0)).toAdd : ℂ)) = 0 := by
    simp only [hγ, map_one]
    change (∑ j, z j * ((0 : ℝ) : ℂ)) = 0
    simp
  rw [hz, Complex.exp_zero, one_mul] at hd
  simpa only [splitFlagParameterCharacter_apply] using hd


omit [Fintype Z] [DecidableEq Z] [Fintype J] [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] in
/-- For a positive graded quotient, only the positive signed active axes
contribute to the trace of the coroot. The two contributions are one
and minus one, respectively. -/
theorem realSplitTwoLineWall_positiveGrade_trace (a : ℝ) (ha : 0 < a)
    (hy : ∀ k : Fin 2, 0 < (if ε (ax k) then -x (ax k) else x (ax k))) :
    (∑ i : lemma47SplitFibre x a, swt D i.val) =
      (if (if ε (ax 0) then -x (ax 0) else x (ax 0)) = a then (1 : ℝ) else 0) -
      (if (if ε (ax 1) then -x (ax 1) else x (ax 1)) = a then (1 : ℝ) else 0) := by
  classical
  have hsplit : (∑ i : lemma47SplitFibre x a, swt D i.val) =
      (∑ i : Fin n, if x i = a then D i else 0) -
      (∑ i : Fin n, if -x i = a then D i else 0) := by
    calc
      _ = ∑ i : Fin n ⊕ Fin n, if swt x i = a then swt D i else 0 := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_subtype
        simp
      _ = _ := by
        rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change (if -x i = a then -D i else 0) = -(if -x i = a then D i else 0)
        split <;> simp
  let b (k : Fin 2) : ℝ := if ε (ax k) then -1 else 1
  have hne : ax 1 ≠ ax 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0)
    (realSplitTwoLineWallAxes_injective I e p q hpq f h)
  have hs (y : Fin n → ℝ) :
      (∑ i : Fin n, if y i = a then D i else 0) =
      (if y (ax 0) = a then b 0 else 0) - (if y (ax 1) = a then b 1 else 0) := by
    have hg (i : Fin n) : (if y i = a then D i else 0) =
        (if i = ax 0 then (if y (ax 0) = a then b 0 else 0) else 0) -
        (if i = ax 1 then (if y (ax 1) = a then b 1 else 0) else 0) := by
      by_cases h₀ : i = ax 0
      · subst i
        simp [b, realSplitTwoLineWallCoroot, hne.symm]
      · by_cases h₁ : i = ax 1
        · subst i
          by_cases hya : y (ax 1) = a <;> by_cases hb : S (ax 1) < 0 <;>
            simp [b, realSplitTwoLineWallCoroot, hne, hya, hb]
        · simp [realSplitTwoLineWallCoroot, h₀, h₁]
    simp_rw [hg]
    simp
  rw [hsplit, hs x, hs (fun i ↦ -x i)]
  have hp (k : Fin 2) :
      (if x (ax k) = a then b k else 0) - (if -x (ax k) = a then b k else 0) =
        if (if ε (ax k) then -x (ax k) else x (ax k)) = a then 1 else 0 := by
    have hk := hy k
    by_cases h : S (ax k) < 0
    · have hz : x (ax k) ≠ a := by
        simp [h] at hk
        linarith
      by_cases hy' : -x (ax k) = a <;> simp [b, h, hz, hy']
    · have hz : -x (ax k) ≠ a := by
        simp [h] at hk
        linarith
      simp only [b, h, decide_false, Bool.false_eq_true, if_false, hz, sub_zero]
  rw [← hp 0, ← hp 1]
  ring

/-- The actual determinant character has derivative equal to the difference
of the two inducing exponents when every prescribed grade is positive and
the two active grades occur once among those grades. -/
theorem realSplitTwoLineWall_parameterCharacter_hasDerivAt_sub
    {L' : Type} [Fintype L'] (a : L' → ℝ) (z : L' → ℂ)
    (i₀ i₁ : L') (ha : Function.Injective a) (ha₀ : ∀ j, 0 < a j)
    (h₀ : a i₀ = if ε (ax 0) then -x (ax 0) else x (ax 0))
    (h₁ : a i₁ = if ε (ax 1) then -x (ax 1) else x (ax 1)) :
    HasDerivAt (fun t : ℝ ↦ (splitFlagParameterCharacter x a z (γ t) : ℂ))
      (z i₀ - z i₁) 0 := by
  classical
  have hy (k : Fin 2) : 0 < (if ε (ax k) then -x (ax k) else x (ax k)) := by
    fin_cases k
    · exact h₀ ▸ ha₀ i₀
    · exact h₁ ▸ ha₀ i₁
  have h := realSplitTwoLineWall_parameterCharacter_hasDerivAt
    I e d p q hpq hd hpqval he f x a z
  have ht (j : L') : (∑ i : lemma47SplitFibre x (a j), swt D i.val) =
      (if j = i₀ then (1 : ℝ) else 0) - (if j = i₁ then (1 : ℝ) else 0) := by
    rw [realSplitTwoLineWall_positiveGrade_trace I e d p q hpq f x _ (ha₀ j) hy, ← h₀, ← h₁]
    simp only [ha.eq_iff, eq_comm (a := i₀) (b := j), eq_comm (a := i₁) (b := j)]
  have hs : (∑ j, z j * (∑ i : lemma47SplitFibre x (a j), swt D i.val : ℝ)) = z i₀ - z i₁ := by
    simp only [ht, Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp
  rw [hs] at h
  exact h


/-- On a coordinate subspace, the embedded positive torus has the
corresponding positive diagonal entries. -/
theorem realSplitTwoLineWallDiagonalCurve_submatrix
    {A : Type} [DecidableEq A] (b : A ↪ (Fin n ⊕ Fin n)) (t : ℝ) :
    (γ t).val.val.submatrix b b =
      Matrix.diagonal (fun i ↦ Real.exp (swt (fun j ↦ t * D j) (b i))) := by
  change (Φ (sl2Diagonal t)).val.submatrix b b = _
  rw [realSplitTwoLineWallRoot_diagonal_matrix, Matrix.submatrix_diagonal_embedding]
  rfl

/-- The determinant on each coordinate subspace is positive, so its
determinant-sign character and every power have value one. -/
theorem realSplitTwoLineWallDiagonalCurve_submatrix_det_pos
    {A : Type} [Fintype A] [DecidableEq A] (b : A ↪ (Fin n ⊕ Fin n)) (t : ℝ) :
    0 < ((γ t).val.val.submatrix b b).det := by
  rw [realSplitTwoLineWallDiagonalCurve_submatrix, Matrix.det_diagonal]
  exact Finset.prod_pos (fun _ _ ↦ Real.exp_pos _)

/-- The embedded torus acts trivially on a coordinate subspace that
uses neither active axis nor its symplectic partner. -/
theorem realSplitTwoLineWallDiagonalCurve_submatrix_eq_one
    {A : Type} [DecidableEq A] (b : A ↪ (Fin n ⊕ Fin n))
    (hb : ∀ i k, Sum.elim id id (b i) ≠ ax k) (t : ℝ) :
    (γ t).val.val.submatrix b b = 1 := by
  rw [realSplitTwoLineWallDiagonalCurve_submatrix, ← Matrix.diagonal_one]
  congr 1
  funext i
  have h (j : Fin n) (h₀ : j ≠ ax 0) (h₁ : j ≠ ax 1) : D j = 0 := by
    simp [realSplitTwoLineWallCoroot, h₀, h₁]
  have h₀ := hb i 0
  have h₁ := hb i 1
  cases hb' : b i with
  | inl j =>
    simp only [hb', Sum.elim_inl, id_eq] at h₀ h₁
    change Real.exp (swt (fun j ↦ t * D j) (Sum.inl j)) = 1
    simp [OrdinaryInduction.splitDiagonalWeights, h j h₀ h₁]
  | inr j =>
    simp only [hb', Sum.elim_inr, id_eq] at h₀ h₁
    change Real.exp (swt (fun j ↦ t * D j) (Sum.inr j)) = 1
    simp [OrdinaryInduction.splitDiagonalWeights, h j h₀ h₁]

end Wall

end ClassicalFPP.SectionFour
