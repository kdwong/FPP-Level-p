import ClassicalFPP.SectionFourTwoLineWallRefinement
import ClassicalFPP.SectionFourTrivialParabolicGroup
import ClassicalFPP.SectionFourTwoLineBruhatCharacter

/-! The Levi projection of the active upper unipotent subgroup. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private theorem diagonal_semiconj_zero_of_ne
    {A : Type*} (x y : A → ℝ) [Fintype A] [DecidableEq A] (Q : Matrix A A ℝ)
    (hQ : Q * Matrix.diagonal x = Matrix.diagonal y * Q)
    (i j : A) (h : y i ≠ x j) : Q i j = 0 := by
  have hv := congrArg (fun T : Matrix A A ℝ ↦ T i j) hQ
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hv
  by_contra hne
  exact h (mul_right_cancel₀ hne (by simpa only [mul_comm] using hv)).symm

private theorem conjugate_eq_zero_on_equal_grades
    {A : Type*} [Fintype A] [DecidableEq A]
    (x y : A → ℝ) (Q Qi M : Matrix A A ℝ)
    (hl : Qi * Q = 1) (hr : Q * Qi = 1)
    (hq : Q * Matrix.diagonal x = Matrix.diagonal y * Q)
    (hM : ∀ i j, x i = x j → M i j = 0) :
    ∀ i j, y i = y j → (Q * M * Qi) i j = 0 := by
  have hqi : Qi * Matrix.diagonal y = Matrix.diagonal x * Qi := by
    calc
      Qi * Matrix.diagonal y = Qi * (Matrix.diagonal y * Q) * Qi := by
        rw [mul_assoc, mul_assoc, hr, mul_one]
      _ = Qi * (Q * Matrix.diagonal x) * Qi := by rw [hq]
      _ = Matrix.diagonal x * Qi := by rw [← mul_assoc Qi Q, hl, one_mul]
  have hmid (i j : A) (hij : y i = x j) : (Q * M) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : y i = x k
    · rw [hM k j (hk.symm.trans hij), mul_zero]
    · rw [diagonal_semiconj_zero_of_ne x y Q hq i k hk, zero_mul]
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : x k = y j
  · rw [hmid i k (hij.trans hk.symm), zero_mul]
  · rw [diagonal_semiconj_zero_of_ne y x Qi hqi k j hk, mul_zero]

local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- A compact sign change transports identity on the graded quotients
of a real symplectic flag. -/
theorem splitFlagSignChange_equalGrade_identity_iff
    {A : Type} [Fintype A] [DecidableEq A] (ε : A → Bool)
    (x : A → ℝ) (g : Matrix.symplecticGroup A ℝ) :
    let y (i : A) := if ε i then -x i else x i
    (∀ i j, swt y i = swt y j → (MulAut.conj (splitFlagSignChange ε) g).val i j = (1 : Matrix _ _ ℝ) i j) ↔
    (∀ i j, swt x i = swt x j → g.val i j = (1 : Matrix _ _ ℝ) i j) := by
  intro y
  let Q := splitFlagSignChange ε
  have hl : Q⁻¹.val * Q.val = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  have hr : Q.val * Q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  have hq : Q.val * Matrix.diagonal (swt x) = Matrix.diagonal (swt y) * Q.val :=
    splitFlagSignChange_diagonal ε x
  have hqi : Q⁻¹.val * Matrix.diagonal (swt y) = Matrix.diagonal (swt x) * Q⁻¹.val := by
    calc
      _ = Q⁻¹.val * (Matrix.diagonal (swt y) * Q.val) * Q⁻¹.val := by
        rw [mul_assoc, mul_assoc, hr, mul_one]
      _ = Q⁻¹.val * (Q.val * Matrix.diagonal (swt x)) * Q⁻¹.val := by rw [hq]
      _ = _ := by rw [← mul_assoc Q⁻¹.val Q.val, hl, one_mul]
  constructor
  · intro h i j hij
    have hzero := conjugate_eq_zero_on_equal_grades (swt y) (swt x) Q⁻¹.val Q.val
      ((MulAut.conj Q g).val - 1) hr hl hqi (fun k l hkl ↦ sub_eq_zero.mpr (h k l hkl)) i j hij
    have he : Q⁻¹.val * ((MulAut.conj Q g).val - 1) * Q.val = g.val - 1 := by
      change Q⁻¹.val * (Q.val * g.val * Q⁻¹.val - 1) * Q.val = _
      rw [mul_sub, sub_mul, mul_one, ← mul_assoc Q⁻¹.val (Q.val * g.val), ← mul_assoc Q⁻¹.val Q.val,
        hl, one_mul, mul_assoc g.val, hl, mul_one]
    rw [he] at hzero
    exact sub_eq_zero.mp hzero
  · intro h i j hij
    have hzero := conjugate_eq_zero_on_equal_grades (swt x) (swt y) Q.val Q⁻¹.val
      (g.val - 1) hl hr hq (fun k l hkl ↦ sub_eq_zero.mpr (h k l hkl)) i j hij
    rw [mul_sub, sub_mul, mul_one, hr] at hzero
    exact sub_eq_zero.mp hzero

section Coarse

variable {Z J L : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (φ : J → Option L) (e : Z ⊕ Sigma I ≃ Fin n)

local notation "Z₀" => splitCoarseResidual (Z := Z) I φ
local notation "B" => splitCoarseBlock I φ
local notation "E" => ((splitCoarseAxisEquiv I φ).trans e)

/-- A product acting as the identity on the refined graded quotients
of its positive and negative blocks acts as the identity on every
graded quotient of the ambient flag. -/
theorem realSplitCoarseLeviEquiv_equalGrade_identity
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ)
    (hplus : ∀ j (u v : B j), x (E (.inr ⟨j, u⟩)) = x (E (.inr ⟨j, v⟩)) →
      (g j).val u v = (1 : Matrix _ _ ℝ) u v)
    (hminus : ∀ j (u v : B j), x (E (.inr ⟨j, u⟩)) = x (E (.inr ⟨j, v⟩)) →
      ((g j)⁻¹).val.transpose u v = (1 : Matrix _ _ ℝ) u v) :
    ∀ i j, swt x i = swt x j →
      (realSplitCoarseLeviEquiv I φ e d hd he (1, g)).val.val i j = (1 : Matrix _ _ ℝ) i j := by
  classical
  let M := (lemma47SplitLeviEquiv B d hd he ((1 : Matrix.symplecticGroup Z₀ ℝ), g)).val.val
  let f := Equiv.sumCongr E E
  let c := Equiv.sumSumSumComm Z₀ (Sigma B) Z₀ (Sigma B)
  have hm : Matrix.reindex c c M = Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
        (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))) :=
    lemma47SplitLeviEquiv_matrix B d hd he (1 : Matrix.symplecticGroup Z₀ ℝ) g
  have hb (a : Sigma B → ℝ) (D : ∀ j, Matrix (B j) (B j) ℝ)
      (hD : ∀ j (u v : B j), a ⟨j, u⟩ = a ⟨j, v⟩ → D j u v = (1 : Matrix _ _ ℝ) u v) :
      ∀ i j, a i = a j → Matrix.blockDiagonal' D i j = (1 : Matrix _ _ ℝ) i j := by
    rintro ⟨i, u⟩ ⟨j, v⟩ hij
    rw [← Matrix.blockDiagonal'_one]
    by_cases h : i = j
    · subst j
      simp only [Matrix.blockDiagonal'_apply_eq, Pi.one_apply]
      exact hD i u v hij
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  have hh : ∀ i j, swt x (f (c.symm i)) = swt x (f (c.symm j)) →
      (Matrix.reindex c c M) i j = (1 : Matrix _ _ ℝ) i j := by
    have h1 : Matrix.fromBlocks (1 : Matrix (Z₀ ⊕ Z₀) (Z₀ ⊕ Z₀) ℝ) 0 0
        (Matrix.fromBlocks (1 : Matrix (Sigma B) (Sigma B) ℝ) 0 0
          (1 : Matrix (Sigma B) (Sigma B) ℝ)) = 1 := by
      simp only [Matrix.fromBlocks_one]
      ext u v
      simp [Matrix.one_apply]
    rw [hm, ← h1]
    rintro (u | (u | u)) (v | (v | v)) hv
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hb (fun w ↦ x (E (.inr w))) _ hplus u v hv
    · rfl
    · rfl
    · rfl
    · change -(x (E (.inr u))) = -(x (E (.inr v))) at hv
      exact hb (fun w ↦ x (E (.inr w))) _ hminus u v (neg_injective hv)
  intro i j hij
  obtain ⟨a,rfl⟩ := f.surjective i
  obtain ⟨b,rfl⟩ := f.surjective j
  have h' := hh (c a) (c b) (by simpa only [Equiv.symm_apply_apply] using hij)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h'
  change Matrix.reindex f f M (f a) (f b) = (1 : Matrix _ _ ℝ) (f a) (f b)
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.one_apply, f.injective.eq_iff, c.injective.eq_iff] using h'

end Coarse

section Wall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)

local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "J₁" => (⟨p, hpq⟩ : L)
local notation "B" => splitCoarseBlock I C
local notation "E" => ((splitCoarseAxisEquiv I C).trans e)
local notation "S" => lemma47SplitAxis I e d
local notation "ε" => (fun i ↦ decide (S i < 0))
local notation "y" => (fun i : Fin n ↦ if ε i then -x i else x i)
local notation "axis" => realSplitTwoLineWallAxes I e p q hpq f
local notation "Φ" => realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f

/-- The upper unipotent element of the two-line root group acts as the
identity on every graded quotient of the refined real symplectic flag
when the two signed grades are strictly ordered. -/
theorem realSplitTwoLineWall_upperUnipotent_equalGrade_identity
    (horder : y (axis 1) < y (axis 0)) (u : ℝ) :
    ∀ i j, swt x i = swt x j → (Φ (sl2Unipotent u)).val i j = (1 : Matrix _ _ ℝ) i j := by
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom (Matrix.SpecialLinearGroup.toGL (sl2Unipotent u))
  let M := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, Pi.mulSingle J₁ A)
  have hX : MulAut.conj (splitFlagSignChange ε) (Φ (sl2Unipotent u)) = M.val := by
    change ((splitFlagSignChange_leviEquiv S)
      ((splitFlagSignChange_leviEquiv S).symm _)).val = M.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  apply (splitFlagSignChange_equalGrade_identity_iff ε x (Φ (sl2Unipotent u))).mp
  rw [hX]
  have heq (i j : Fin 2) (h : y (axis i) = y (axis j)) : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (horder.ne h.symm).elim
    · exact (horder.ne h).elim
    · rfl
  have huv (i j : B J₁) (h : y (E (.inr ⟨J₁,i⟩)) = y (E (.inr ⟨J₁,j⟩))) : i = j := by
    obtain ⟨i,rfl⟩ := g.surjective i
    obtain ⟨j,rfl⟩ := g.surjective j
    exact congrArg g (heq i j h)
  apply realSplitCoarseLeviEquiv_equalGrade_identity I C e _ _ _ y
  · intro j i l hil
    by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same]
      obtain rfl := huv i l hil
      obtain ⟨i,rfl⟩ := g.surjective i
      change (Matrix.reindex g g (sl2Unipotent u).val) (g i) (g i) = _
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq]
      fin_cases i <;> simp [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    · rw [Pi.mulSingle_eq_of_ne hj, Units.val_one]
  · intro j i l hil
    by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same]
      obtain rfl := huv i l hil
      obtain ⟨i,rfl⟩ := g.surjective i
      dsimp only [A]
      rw [← map_inv, ← map_inv]
      change (Matrix.reindex g g ((sl2Unipotent u)⁻¹).val) (g i) (g i) = _
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq]
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> simp [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]
    · rw [Pi.mulSingle_eq_of_ne hj, inv_one, Units.val_one, Matrix.transpose_one]

/-- The Levi retraction kills the upper unipotent part of the embedded
two-line Borel. -/
theorem realSplitTwoLineWallBorel_upperUnipotent_leviRetraction
    (horder : y (axis 1) < y (axis 0)) (u : ℝ) :
    splitFlagLeviRetraction x
      (realSplitTwoLineWallBorel I e d p q hpq hd hpqval he f x horder.le
        (twoLineBorelUnipotent u)) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [splitFlagLeviRetraction_apply]
  by_cases h : swt x i = swt x j
  · rw [if_pos h]
    exact realSplitTwoLineWall_upperUnipotent_equalGrade_identity I e d p q hpq hd hpqval he
      f x horder u i j h
  · rw [if_neg h]
    exact (Matrix.one_apply_ne (fun hij : i = j ↦ h (congrArg (swt x) hij))).symm

end Wall

end ClassicalFPP.SectionFour

