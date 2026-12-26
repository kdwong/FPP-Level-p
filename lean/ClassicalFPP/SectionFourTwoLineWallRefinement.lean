import Mathlib.Topology.Instances.Matrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterConjugation
import ClassicalFPP.SectionFourTwoLineWallRoot
import ClassicalFPP.SectionThreeSl2Factorization
import ClassicalFPP.SectionFourTwoLineBruhatIntegral

/-! The refined parabolic inside the product coordinates at a split wall. -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private theorem blockTriangular_conj_of_diagonals
    {A : Type*} [Fintype A] [DecidableEq A]
    (x y : A → ℝ) (q qi M : Matrix A A ℝ)
    (hl : qi * q = 1) (hr : q * qi = 1)
    (hq : q * Matrix.diagonal x = Matrix.diagonal y * q)
    (hM : M.BlockTriangular (fun i ↦ -x i)) :
    (q * M * qi).BlockTriangular (fun i ↦ -y i) := by
  have hqi : qi * Matrix.diagonal y = Matrix.diagonal x * qi := by
    have h := congrArg (fun T : Matrix A A ℝ ↦ qi * T * qi) hq
    change qi * (q * Matrix.diagonal x) * qi = qi * (Matrix.diagonal y * q) * qi at h
    calc
      qi * Matrix.diagonal y = qi * (Matrix.diagonal y * q) * qi := by
        rw [mul_assoc, mul_assoc, hr, mul_one]
      _ = qi * (q * Matrix.diagonal x) * qi := h.symm
      _ = Matrix.diagonal x * qi := by rw [← mul_assoc qi q, hl, one_mul]
  have hqs (i j : A) (h : y i ≠ x j) : q i j = 0 := by
    have hv := congrArg (fun T : Matrix A A ℝ ↦ T i j) hq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hv
    by_contra hne
    apply h
    exact (mul_right_cancel₀ hne (by simpa only [mul_comm] using hv)).symm
  have hqis (i j : A) (h : x i ≠ y j) : qi i j = 0 := by
    have hv := congrArg (fun T : Matrix A A ℝ ↦ T i j) hqi
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hv
    by_contra hne
    apply h
    exact (mul_right_cancel₀ hne (by simpa only [mul_comm] using hv)).symm
  have hmid (i j : A) (hij : y i < x j) : (q * M) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : y i = x k
    · rw [hM (neg_lt_neg (hk ▸ hij)), mul_zero]
    · rw [hqs i k hk, zero_mul]
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : x k = y j
  · rw [hmid i k (hk.symm ▸ neg_lt_neg_iff.mp hij), zero_mul]
  · rw [hqis k j hk, mul_zero]

/-- Conjugating by the prescribed compact quarter-turns carries the
whole refined flag to the flag with the indicated grades reversed. -/
theorem splitFlagSignChange_conjugation_mem_parabolic
    {A : Type} [Fintype A] [DecidableEq A] (ε : A → Bool)
    (x : A → ℝ) (g : Matrix.symplecticGroup A ℝ) :
    MulAut.conj (splitFlagSignChange ε) g ∈
        symplecticSplitFlagParabolic (fun i ↦ if ε i then -x i else x i) ↔
      g ∈ symplecticSplitFlagParabolic x := by
  let q := splitFlagSignChange ε
  let a := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
  let b := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
    (fun i ↦ if ε i then -x i else x i)
  have hl : q⁻¹.val * q.val = 1 := congrArg Subtype.val (inv_mul_cancel q)
  have hr : q.val * q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel q)
  have hq : q.val * Matrix.diagonal a = Matrix.diagonal b * q.val :=
    splitFlagSignChange_diagonal ε x
  change (q.val * g.val * q⁻¹.val).BlockTriangular (fun i ↦ -b i) ↔
    g.val.BlockTriangular (fun i ↦ -a i)
  refine ⟨fun h ↦ ?_, blockTriangular_conj_of_diagonals a b q.val q⁻¹.val g.val hl hr hq⟩
  have hqi : q⁻¹.val * Matrix.diagonal b = Matrix.diagonal a * q⁻¹.val := by
    have h := congrArg (fun T : Matrix (A ⊕ A) (A ⊕ A) ℝ ↦ q⁻¹.val * T * q⁻¹.val) hq
    calc
      _ = q⁻¹.val * (Matrix.diagonal b * q.val) * q⁻¹.val := by
        rw [mul_assoc, mul_assoc, hr, mul_one]
      _ = q⁻¹.val * (q.val * Matrix.diagonal a) * q⁻¹.val := h.symm
      _ = _ := by rw [← mul_assoc q⁻¹.val q.val, hl, one_mul]
  have h' := blockTriangular_conj_of_diagonals b a q⁻¹.val q.val
    (q.val * g.val * q⁻¹.val) hr hl hqi h
  rw [← mul_assoc q⁻¹.val (q.val * g.val) q⁻¹.val, ← mul_assoc q⁻¹.val q.val,
    hl, one_mul, mul_assoc, hl, mul_one] at h'
  exact h'


section Coarse

private theorem blockTriangular_of_blockDiagonal_family
    {J : Type*} [DecidableEq J] {I : J → Type*}
    (a : Sigma I → ℝ) (M : ∀ j, Matrix (I j) (I j) ℝ)
    (h : ∀ j, (M j).BlockTriangular (fun i ↦ a ⟨j, i⟩)) :
    (Matrix.blockDiagonal' M).BlockTriangular a := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hv
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    exact h i hv
  · exact Matrix.blockDiagonal'_apply_ne M u v hij

variable {Z J L : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (φ : J → Option L) (e : Z ⊕ Sigma I ≃ Fin n)

local notation "Z₀" => splitCoarseResidual (Z := Z) I φ
local notation "B" => splitCoarseBlock I φ
local notation "E" => ((splitCoarseAxisEquiv I φ).trans e)
local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- A refined parabolic in the coarser Levi is the product of the
parabolics determined by the restrictions of the refined flag to the
symplectic residual space and the positive general linear blocks. -/
theorem realSplitCoarseLeviEquiv_mem_refinedParabolic_iff
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (A : Matrix.symplecticGroup Z₀ ℝ)
    (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ) :
    (realSplitCoarseLeviEquiv I φ e d hd he (A, g)).val ∈ symplecticSplitFlagParabolic x ↔
      A ∈ symplecticSplitFlagParabolic (fun u ↦ x (E (.inl u))) ∧
        ∀ j, (g j).val.BlockTriangular (fun u ↦ -x (E (.inr ⟨j, u⟩))) := by
  let M := (lemma47SplitLeviEquiv B d hd he (A, g)).val.val
  let f := Equiv.sumCongr E E
  let r (a : (Z₀ ⊕ Sigma B) ⊕ (Z₀ ⊕ Sigma B)) := -swt x (f a)
  let c := Equiv.sumSumSumComm Z₀ (Sigma B) Z₀ (Sigma B)
  change (Matrix.reindex f f M).BlockTriangular (fun i ↦ -swt x i) ↔ _
  rw [Matrix.blockTriangular_reindex_iff]
  change M.BlockTriangular r ↔ _
  have hm : Matrix.reindex c c M = Matrix.fromBlocks A.val 0 0
      (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
        (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))) :=
    lemma47SplitLeviEquiv_matrix B d hd he A g
  have hc : (Matrix.reindex c c M).BlockTriangular (r ∘ c.symm) ↔ M.BlockTriangular r := by
    simp only [Matrix.blockTriangular_reindex_iff, Function.comp_def, Equiv.symm_apply_apply]
  have hr (u : Z₀ ⊕ Z₀) :
      r (c.symm (.inl u)) = -swt (fun i ↦ x (E (.inl i))) u := by
    cases u <;> rfl
  rw [← hc, hm]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u v hv
      exact h (i := .inl u) (j := .inl v) (by simpa only [Function.comp_apply, hr] using hv)
    · intro j u v hv
      have hz := h (i := .inr (.inl ⟨j,u⟩)) (j := .inr (.inl ⟨j,v⟩)) hv
      simpa only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
        Matrix.blockDiagonal'_apply_eq] using hz
  · rintro ⟨hA, h⟩ (u | (u | u)) (v | (v | v)) hv
    · exact hA (by simpa only [Function.comp_apply, hr] using hv)
    · rfl
    · rfl
    · rfl
    · exact blockTriangular_of_blockDiagonal_family
        (fun w ↦ -x (E (.inr w))) _ h hv
    · rfl
    · rfl
    · rfl
    · change -(-x (E (.inr v))) < -(-x (E (.inr u))) at hv
      simp only [neg_neg] at hv
      refine blockTriangular_of_blockDiagonal_family (fun w ↦ x (E (.inr w)))
        (fun j ↦ ((g j)⁻¹).val.transpose) (fun j i l hlt ↦ ?_) hv
      let : Invertible ((g j).val) := (g j).invertible
      have hi := Matrix.blockTriangular_inv_of_blockTriangular (h j)
      change ((g j)⁻¹).val l i = 0
      rw [Matrix.coe_units_inv]
      exact hi (neg_lt_neg hlt)

/-- A product with identity residual factor belongs to a refined real
symplectic parabolic if every positive general linear block preserves the
restriction of the refined flag to that block. -/
theorem realSplitCoarseLeviEquiv_mem_refinedParabolic
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ)
    (h : ∀ j, (g j).val.BlockTriangular (fun u ↦ -x (E (.inr ⟨j, u⟩)))) :
    (realSplitCoarseLeviEquiv I φ e d hd he (1, g)).val ∈ symplecticSplitFlagParabolic x := by
  exact (realSplitCoarseLeviEquiv_mem_refinedParabolic_iff I φ e d hd he x 1 g).2
    ⟨(symplecticSplitFlagParabolic _).one_mem, h⟩

/-- Product coordinates on the parabolic cut out in the coarser Levi.
An integral grading of each positive factor may be used whenever it
induces the order of the restricted real grading. -/
def realSplitCoarseLeviRelativeParabolicEquiv
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (m : ∀ j, B j → ℤ)
    (hm : ∀ j (u v : B j), -m j v < -m j u ↔
      -x (E (.inr ⟨j,v⟩)) < -x (E (.inr ⟨j,u⟩))) :
    let y := lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d)
    (symplecticSplitFlagParabolic (fun u ↦ x (E (.inl u))) ×
      (∀ j, @Langlands.RealCoveringGroups.cocharacterMatrixStabilizer (B j) ℝ _ _ _ (m j))) ≃*
        ↥((symplecticSplitFlagParabolic x).comap
          (symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)).subtype) := by
  intro y
  let T := realSplitCoarseLeviEquiv I φ e d hd he
  let D := (symplecticSplitFlagParabolic x).comap
    (symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)).subtype
  let S := symplecticSplitFlagParabolic (fun u ↦ x (E (.inl u)))
  let P (j : L) := @Langlands.RealCoveringGroups.cocharacterMatrixStabilizer (B j) ℝ _ _ _ (m j)
  have h (A : Matrix.symplecticGroup Z₀ ℝ) (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ) :
      T (A, g) ∈ D ↔ A ∈ S ∧ ∀ j, g j ∈ P j := by
    change (T (A,g)).val ∈ symplecticSplitFlagParabolic x ↔ _
    rw [realSplitCoarseLeviEquiv_mem_refinedParabolic_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    change (g j).val.BlockTriangular _ ↔ (g j).val.BlockTriangular _
    constructor
    · intro hg u v hv
      exact hg ((hm j u v).mp hv)
    · intro hg u v hv
      exact hg ((hm j u v).mpr hv)
  refine
    { toFun := fun u ↦ ⟨T (u.1.val, fun j ↦ (u.2 j).val),
        (h _ _).2 ⟨u.1.property, fun j ↦ (u.2 j).property⟩⟩
      invFun := fun p ↦
        let u := T.symm p.val
        have hp : T (u.1, u.2) ∈ D := by
          rw [Prod.eta, T.apply_symm_apply]
          exact p.property
        let hu := (h u.1 u.2).1 hp
        (⟨u.1, hu.1⟩, fun j ↦ ⟨u.2 j, hu.2 j⟩)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      change (T.symm (T (z.1.val, fun j ↦ (z.2 j).val))).1 = z.1.val
      rw [T.symm_apply_apply]
    · funext j
      apply Subtype.ext
      change (T.symm (T (z.1.val, fun k ↦ (z.2 k).val))).2 j = (z.2 j).val
      rw [T.symm_apply_apply]
  · intro p
    apply Subtype.ext
    exact T.apply_symm_apply p.val
  · intro u v
    apply Subtype.ext
    exact T.map_mul (u.1.val, fun j ↦ (u.2 j).val) (v.1.val, fun j ↦ (v.2 j).val)

open scoped Matrix.Norms.Operator

/-- The product coordinates on a coarser Levi preserve its real
matrix-group topology. -/
def realSplitCoarseLeviContinuousMulEquiv
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) :
    let y := lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d)
    (Matrix.symplecticGroup Z₀ ℝ × (∀ j, Matrix.GeneralLinearGroup (B j) ℝ)) ≃ₜ*
      ↥(symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)) := by
  intro y
  let U := Matrix.symplecticGroup Z₀ ℝ × (∀ j, Matrix.GeneralLinearGroup (B j) ℝ)
  let H := ↥(symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y))
  let T : U ≃* H := realSplitCoarseLeviEquiv I φ e d hd he
  let f := Equiv.sumCongr E E
  let c := Equiv.sumSumSumComm Z₀ (Sigma B) Z₀ (Sigma B)
  let k := f.symm.trans c
  let P (z : U) := Matrix.fromBlocks z.1.val 0 0
    (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (z.2 j).val)) 0 0
      (Matrix.blockDiagonal' (fun j ↦ ((z.2 j)⁻¹).val.transpose)))
  have hmatrix (z : U) : Matrix.reindex k k (T z).val.val = P z := by
    let M := (lemma47SplitLeviEquiv B d hd he z).val.val
    change Matrix.reindex k k (Matrix.reindex f f M) = P z
    have h := lemma47SplitLeviEquiv_matrix B d hd he z.1 z.2
    exact (show Matrix.reindex k k (Matrix.reindex f f M) = Matrix.reindex c c M by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, k, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply]).trans h
  have hPos : Continuous (fun z : U ↦ fun j : L ↦ (z.2 j).val) :=
    continuous_pi fun j ↦ Units.continuous_val.comp ((continuous_apply j).comp continuous_snd)
  have hNeg : Continuous (fun z : U ↦ fun j : L ↦ ((z.2 j)⁻¹).val.transpose) :=
    continuous_pi fun j ↦
      (Units.continuous_val.comp (((continuous_apply j).comp continuous_snd).inv)).matrix_transpose
  have hP : Continuous P :=
    (continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (hPos.matrix_blockDiagonal'.matrix_fromBlocks continuous_const continuous_const
        hNeg.matrix_blockDiagonal')
  have hcoord (g : H) : Matrix.reindex k k g.val.val = P (T.symm g) := by
    rw [← hmatrix, T.apply_symm_apply]
  refine
    { toMulEquiv := T
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun z : U ↦ (T z).val.val)
    exact (hP.matrix_reindex k.symm k.symm).congr (fun z ↦ by
      rw [← hmatrix]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply])
  · have hNative : Continuous (fun g : H ↦ g.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hK : Continuous (fun g : H ↦ Matrix.reindex k k g.val.val) :=
      hNative.matrix_reindex k k
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      apply continuous_matrix
      intro i j
      exact (hK.matrix_elem (.inl i) (.inl j)).congr fun g ↦ by
        rw [hcoord]
        rfl
    · apply continuous_pi
      intro j
      apply Units.isOpenEmbedding_val.continuous_iff.mpr
      apply continuous_matrix
      intro u v
      exact (hK.matrix_elem (.inr (.inl ⟨j,u⟩)) (.inr (.inl ⟨j,v⟩))).congr fun g ↦ by
        change (Matrix.reindex k k g.val.val) (.inr (.inl ⟨j,u⟩)) (.inr (.inl ⟨j,v⟩)) =
          ((T.symm g).2 j).val u v
        rw [hcoord]
        simp only [P, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal'_apply_eq]

set_option maxHeartbeats 1700000 in
/-- Product coordinates on the relative parabolic are also an
isomorphism of topological groups. -/
def realSplitCoarseLeviRelativeParabolicTopEquiv
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d) (x : Fin n → ℝ)
    (m : ∀ j, B j → ℤ)
    (hm : ∀ j (u v : B j), -m j v < -m j u ↔
      -x (E (.inr ⟨j,v⟩)) < -x (E (.inr ⟨j,u⟩))) :
    let y := lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d)
    (symplecticSplitFlagParabolic (fun u ↦ x (E (.inl u))) ×
      (∀ j, @Langlands.RealCoveringGroups.cocharacterMatrixStabilizer (B j) ℝ _ _ _ (m j))) ≃ₜ*
        ↥((symplecticSplitFlagParabolic x).comap
          (symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)).subtype) := by
  intro y
  let H := symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)
  let D := (symplecticSplitFlagParabolic x).comap H.subtype
  let A := symplecticSplitFlagParabolic (fun u ↦ x (E (.inl u)))
  let C (j : L) := @Langlands.RealCoveringGroups.cocharacterMatrixStabilizer (B j) ℝ _ _ _ (m j)
  let V := ↥A × (∀ j, ↥(C j))
  let W := Matrix.symplecticGroup Z₀ ℝ × (∀ j, Matrix.GeneralLinearGroup (B j) ℝ)
  let T : W ≃ₜ* ↥H := realSplitCoarseLeviContinuousMulEquiv I φ e d hd he
  let F : V ≃* ↥D := realSplitCoarseLeviRelativeParabolicEquiv I φ e d hd he x m hm
  let j (u : V) : W := (u.1.val, fun l ↦ (u.2 l).val)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_pi fun l ↦ continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd))
  have hto (u : V) : (F u).val = T (j u) := rfl
  let r (p : ↥D) : W := T.symm p.val
  have hr : Continuous r := T.symm.continuous.comp continuous_subtype_val
  have hfst (p : ↥D) : (F.symm p).1.val = (r p).1 := rfl
  have hsnd (p : ↥D) (l : L) : ((F.symm p).2 l).val = (r p).2 l := rfl
  change V ≃ₜ* ↥D
  refine { toMulEquiv := F, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_induced_rng.mpr
    exact (T.continuous.comp hj).congr (fun u ↦ (hto u).symm)
  · apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      exact hr.fst.congr (fun p ↦ (hfst p).symm)
    · apply continuous_pi
      intro l
      apply continuous_induced_rng.mpr
      exact ((continuous_apply l).comp hr.snd).congr (fun p ↦ (hsnd p l).symm)

end Coarse

open Langlands.RealCoveringGroups

section Wall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))

local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "J₁" => (⟨p, hpq⟩ : L)
local notation "B" => splitCoarseBlock I C
local notation "E" => ((splitCoarseAxisEquiv I C).trans e)
local notation "S" => lemma47SplitAxis I e d
local notation "ε" => (fun i ↦ decide (S i < 0))
local notation "SL₂" => RealCoveringGroup.RealSL 2

/-- The two active axes in the original defining representation, in
the order used to embed the special linear group. -/
def realSplitTwoLineWallAxes (f : Fin 2 ≃ I p ⊕ I q) (i : Fin 2) : Fin n :=
  E (.inr ⟨J₁, (splitExchangeWallActiveBlockEquiv I p q hpq).symm (f i)⟩)

private theorem realSplitTwoLineWallRoot_mem_flagParabolic
    (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (a : SL₂)
    (ha : let y (i : Fin n) := if ε i then -x i else x i
      a.val.BlockTriangular (fun i ↦ -y (realSplitTwoLineWallAxes I e p q hpq f i))) :
    realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f a ∈ symplecticSplitFlagParabolic x := by
  let y (i : Fin n) := if ε i then -x i else x i
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom (Matrix.SpecialLinearGroup.toGL a)
  let M := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, Pi.mulSingle J₁ A)
  have hM : M.val ∈ symplecticSplitFlagParabolic y := by
    apply realSplitCoarseLeviEquiv_mem_refinedParabolic I C e _ _ _ y
    intro j
    by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same]
      change (Matrix.reindex g g a.val).BlockTriangular _
      rw [Matrix.blockTriangular_reindex_iff]
      exact ha
    · rw [Pi.mulSingle_eq_of_ne hj, Units.val_one]
      exact Matrix.blockTriangular_one
  let X := realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f a
  apply (splitFlagSignChange_conjugation_mem_parabolic ε x X).mp
  have hX : MulAut.conj (splitFlagSignChange ε) X = M.val := by
    change ((splitFlagSignChange_leviEquiv S)
      ((splitFlagSignChange_leviEquiv S).symm _)).val = M.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hX]
  exact hM

/-- The upper triangular subgroup of the two-line root group belongs
to the refined symplectic parabolic when its first signed axis has
grade at least that of its second signed axis. -/
theorem realSplitTwoLineWallRoot_mem_refinedParabolic
    (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (horder : let y (i : Fin n) := if ε i then -x i else x i
      y (realSplitTwoLineWallAxes I e p q hpq f 1) ≤
        y (realSplitTwoLineWallAxes I e p q hpq f 0))
    (a : SL₂) (ha : a ∈ sl2UpperTriangular) :
    realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f a ∈ symplecticSplitFlagParabolic x := by
  refine realSplitTwoLineWallRoot_mem_flagParabolic I e d p q hpq hd hpqval he f x a ?_
  change a.val.BlockTriangular (fun i ↦
    -(if ε (realSplitTwoLineWallAxes I e p q hpq f i) then
      -x (realSplitTwoLineWallAxes I e p q hpq f i) else x (realSplitTwoLineWallAxes I e p q hpq f i)))
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact ((not_lt_of_ge horder) (neg_lt_neg_iff.mp hij)).elim
  · exact ha
  · exact (lt_irrefl _ hij).elim

/-- The entire two-line group belongs to a split parabolic in which the
two active signed axes have equal grades. -/
theorem realSplitTwoLineWallRoot_mem_mergedParabolic
    (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (htie : let y (i : Fin n) := if ε i then -x i else x i
      y (realSplitTwoLineWallAxes I e p q hpq f 1) =
        y (realSplitTwoLineWallAxes I e p q hpq f 0))
    (a : SL₂) :
    realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f a ∈ symplecticSplitFlagParabolic x := by
  refine realSplitTwoLineWallRoot_mem_flagParabolic I e d p q hpq hd hpqval he f x a ?_
  let y (i : Fin n) := if ε i then -x i else x i
  have h (i : Fin 2) :
      y (realSplitTwoLineWallAxes I e p q hpq f i) =
        y (realSplitTwoLineWallAxes I e p q hpq f 0) := by
    fin_cases i
    · rfl
    · exact htie
  change a.val.BlockTriangular (fun i ↦ -y (realSplitTwoLineWallAxes I e p q hpq f i))
  intro i j hij
  exact ((ne_of_lt hij) (congrArg Neg.neg ((h j).trans (h i).symm))).elim

/-- The two-line group as a subgroup of the merged split parabolic. -/
def realSplitTwoLineWallMergedRoot
    (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (htie : let y (i : Fin n) := if ε i then -x i else x i
      y (realSplitTwoLineWallAxes I e p q hpq f 1) =
        y (realSplitTwoLineWallAxes I e p q hpq f 0)) :
    SL₂ →* symplecticSplitFlagParabolic x :=
  (realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f).codRestrict _
    (realSplitTwoLineWallRoot_mem_mergedParabolic I e d p q hpq hd hpqval he f x htie)

/-- The same root embedding on the two-line upper triangular subgroup,
with codomain the actual refined symplectic parabolic. -/
def realSplitTwoLineWallBorel
    (f : Fin 2 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (horder : let y (i : Fin n) := if ε i then -x i else x i
      y (realSplitTwoLineWallAxes I e p q hpq f 1) ≤
        y (realSplitTwoLineWallAxes I e p q hpq f 0)) :
    sl2UpperTriangular →* symplecticSplitFlagParabolic x :=
  ((realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f).comp
    sl2UpperTriangular.subtype).codRestrict _
      (fun a ↦ realSplitTwoLineWallRoot_mem_refinedParabolic I e d p q hpq hd hpqval he
        f x horder a.val a.property)

end Wall

section SignedRelativeParabolic

open scoped Matrix.Norms.Operator

variable {n : ℕ}

local notation "Flag" => symplecticSplitFlagParabolic
local notation "Levi[" x "]" => (Flag x ⊓ Flag (-x))

private local instance wallSymplecticTopologicalGroup :
    IsTopologicalGroup (Matrix.symplecticGroup (Fin n) ℝ) := by
  let f := (Matrix.symplecticGroup (Fin n) ℝ).subtype.toHomUnits
  apply Topology.IsInducing.topologicalGroup f
  have h : Topology.IsEmbedding
      ((fun x : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ ↦
        (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) ∘ f) :=
    Topology.IsEmbedding.subtypeVal
  exact (Units.isOpenEmbedding_val.isEmbedding.of_comp_iff.mp h).isInducing

/-- The compact change of signs is a topological isomorphism of the
original Levi and the Levi for the absolute grades. -/
def splitFlagSignChange_leviTopEquiv (s : Fin n → ℝ) :
    ↥(Levi[s]) ≃ₜ* ↥(Levi[fun i ↦ |s i|]) := by
  let q := splitFlagSignChange (fun i ↦ decide (s i < 0))
  refine { toMulEquiv := splitFlagSignChange_leviEquiv s,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_induced_rng.mpr
    change Continuous (fun g : ↥(Levi[s]) ↦ q * g.val * q⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · apply continuous_induced_rng.mpr
    change Continuous (fun g : ↥(Levi[fun i ↦ |s i|]) ↦ q⁻¹ * g.val * q)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- The same compact conjugation transports the finer parabolic cut out
in the coarser Levi, carrying both gradings simultaneously. -/
def splitFlagSignChange_relativeParabolicTopEquiv (s x : Fin n → ℝ) :
    let y : Fin n → ℝ := fun i ↦ if decide (s i < 0) then -x i else x i
    ↥((Flag x).comap (Levi[s]).subtype) ≃ₜ*
      ↥((Flag y).comap (Levi[fun i ↦ |s i|]).subtype) := by
  intro y
  let D := (Flag x).comap (Levi[s]).subtype
  let D' := (Flag y).comap (Levi[fun i ↦ |s i|]).subtype
  let T := splitFlagSignChange_leviTopEquiv s
  have h (p : ↥(Levi[s])) : T p ∈ D' ↔ p ∈ D :=
    splitFlagSignChange_conjugation_mem_parabolic (fun i ↦ decide (s i < 0)) x p.val
  refine
    { toFun := fun p ↦ ⟨T p.val, (h p.val).2 p.property⟩
      invFun := fun p ↦ ⟨T.symm p.val, (h (T.symm p.val)).1 (by
        rw [T.apply_symm_apply]
        exact p.property)⟩
      left_inv := fun p ↦ Subtype.ext (T.symm_apply_apply p.val)
      right_inv := fun p ↦ Subtype.ext (T.apply_symm_apply p.val)
      map_mul' := fun p q ↦ Subtype.ext (T.map_mul p.val q.val)
      continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

end SignedRelativeParabolic

section SignedWallRelativeProduct

set_option maxHeartbeats 1800000

local notation "Flag" => symplecticSplitFlagParabolic
local notation "Levi[" y "]" => (Flag y ⊓ Flag (-y))
local notation "Rel[" x "," y "]" => ↥((Flag x).comap (Levi[y]).subtype)

private def relativeParabolicGradingEquiv {n : ℕ} (x : Fin n → ℝ)
    {y z : Fin n → ℝ} (h : y = z) : Rel[x,y] ≃ₜ* Rel[x,z] := by
  subst z
  exact ContinuousMulEquiv.refl _

private theorem relativeParabolicGradingEquiv_val {n : ℕ} (x : Fin n → ℝ)
    {y z : Fin n → ℝ} (h : y = z) (u : Rel[x,y]) :
    (relativeParabolicGradingEquiv x h u).val.val = u.val.val := by
  subst z
  rfl

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))

local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "Z₀" => splitCoarseResidual (Z := Z) I C
local notation "B" => splitCoarseBlock I C
local notation "E" => ((splitCoarseAxisEquiv I C).trans e)
local notation "s" => lemma47SplitAxis I e d
local notation "g₀" => (fun j : L ↦ |d j.val|)
local notation "s₀" => lemma47SplitAxis I e (fun j ↦ (C j).elim 0 g₀)
local notation "x₀[" x "]" => (fun i ↦ if decide (s i < 0) then -x i else x i)
local notation "U[" x "]" => symplecticSplitFlagParabolic (fun u : Z₀ ↦ x₀[x] (E (.inl u)))
local notation "G[" m "," j "]" => (@cocharacterMatrixStabilizer (B j) ℝ _ _ _ (m j))
local notation "W[" x "," m "]" => (↥(U[x]) × (∀ j : L, ↥(G[m,j])))

include hpqval in
private theorem realSplitExchangeWall_absoluteGrading : s₀ = fun i ↦ |s i| := by
  rw [lemma47SplitAxis_abs I e d]
  congr 1
  funext i
  by_cases hi : i = q
  · subst i
    simpa [splitExchangeWallLabels] using hpqval
  · simp [splitExchangeWallLabels, hi]

/-- Product coordinates on the relative parabolic of the original
signed exchange wall, with its matrix-group topology. -/
def realSplitExchangeWallRelativeProductTopEquiv (x : Fin n → ℝ)
    (m : ∀ j, B j → ℤ)
    (hm : ∀ j (u v : B j), -m j v < -m j u ↔
      -x₀[x] (E (.inr ⟨j,v⟩)) < -x₀[x] (E (.inr ⟨j,u⟩))) :
    W[x,m] ≃ₜ* Rel[x,s] :=
  let F : W[x,m] ≃ₜ* Rel[x₀[x],s₀] :=
    realSplitCoarseLeviRelativeParabolicTopEquiv I C e g₀
      (fun i ↦ abs_pos.mpr (hd i.val)) he x₀[x] m hm
  let D := relativeParabolicGradingEquiv x₀[x]
    (realSplitExchangeWall_absoluteGrading I e d p q hpq hpqval)
  (F.trans D).trans (splitFlagSignChange_relativeParabolicTopEquiv s x).symm

/-- The product coordinates have the prescribed value in the original
exchange-wall Levi. -/
theorem realSplitExchangeWallRelativeProductTopEquiv_val (x : Fin n → ℝ)
    (m : ∀ j, B j → ℤ)
    (hm : ∀ j (u v : B j), -m j v < -m j u ↔
      -x₀[x] (E (.inr ⟨j,v⟩)) < -x₀[x] (E (.inr ⟨j,u⟩))) (a : W[x,m]) :
    (realSplitExchangeWallRelativeProductTopEquiv I e d p q hpq hd hpqval he x m hm a).val =
      realSplitExchangeWallLeviEquiv I e d p q hpq hd hpqval he (a.1.val, fun j ↦ (a.2 j).val) := by
  apply Subtype.ext
  let F : W[x,m] ≃ₜ* Rel[x₀[x],s₀] :=
    realSplitCoarseLeviRelativeParabolicTopEquiv I C e g₀
      (fun i ↦ abs_pos.mpr (hd i.val)) he x₀[x] m hm
  let D := relativeParabolicGradingEquiv x₀[x]
    (realSplitExchangeWall_absoluteGrading I e d p q hpq hpqval)
  let Q := splitFlagSignChange (fun i ↦ decide (s i < 0))
  let M := realSplitCoarseLeviEquiv I C e g₀ (fun i ↦ abs_pos.mpr (hd i.val)) he
  change (MulAut.conj Q).symm (D (F a)).val.val = _
  have hF : (F a).val.val = (M (a.1.val, fun j ↦ (a.2 j).val)).val := rfl
  have hD : (D (F a)).val.val = (F a).val.val :=
    relativeParabolicGradingEquiv_val _ _ _
  rw [hD, hF]
  rfl

end SignedWallRelativeProduct

end ClassicalFPP.SectionFour

