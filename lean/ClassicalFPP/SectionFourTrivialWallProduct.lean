import ClassicalFPP.SectionFourTrivialSignedLevi

/-! The real Levi factors at signed exchange and end walls. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

local notation "Levi" t => (symplecticSplitFlagParabolic (t) ⊓ symplecticSplitFlagParabolic (- (t)))

/-- Compact conjugation identifies the signed real Levi with the real
Levi of the absolute-value grading. -/
def splitFlagSignChange_leviEquiv {n : ℕ} (x : Fin n → ℝ) :
    ↥(Levi x) ≃* ↥(Levi (fun i ↦ |x i|)) := by
  let q := splitFlagSignChange (fun i ↦ decide (x i < 0))
  let F := MulAut.conj q
  have h (g : Matrix.symplecticGroup (Fin n) ℝ) :
      F g ∈ (Levi (fun i ↦ |x i|)) ↔ g ∈ (Levi x) :=
    splitFlagSignChange_conjugation_mem_levi x g
  exact
    { toFun := fun g ↦ ⟨F g.val, (h g.val).mpr g.property⟩
      invFun := fun g ↦ ⟨F.symm g.val, (h (F.symm g.val)).mp (by
        rw [MulEquiv.apply_symm_apply]; exact g.property)⟩
      left_inv := fun g ↦ Subtype.ext (F.symm_apply_apply g.val)
      right_inv := fun g ↦ Subtype.ext (F.apply_symm_apply g.val)
      map_mul' := fun g h ↦ Subtype.ext (map_mul F g.val h.val) }

/-- The equivalence of real Levis identifies their compact intersections. -/
theorem splitFlagSignChange_leviEquiv_orthogonal_iff {n : ℕ} (x : Fin n → ℝ)
    (g : ↥(Levi x)) :
    (splitFlagSignChange_leviEquiv x g).val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔
      g.val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  have h := splitFlagSignChange_conjugation_mem_compactLevi x g.val
  let f := splitFlagSignChange_leviEquiv x
  change ((f g).val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧ (f g).val ∈
      (Levi (fun i ↦ |x i|))) ↔
      g.val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧ g.val ∈ (Levi x) at h
  exact ⟨fun hk ↦ (h.mp ⟨hk, (f g).property⟩).1, fun hk ↦ (h.mpr ⟨hk, g.property⟩).1⟩
variable {Z J : Type} {n : ℕ} (I : J → Type)
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)

/-- Absolute values of split grades are computed on each labelled block. -/
theorem lemma47SplitAxis_abs :
    (fun i ↦ |lemma47SplitAxis I e d i|) = lemma47SplitAxis I e (fun a ↦ |d a|) := by
  funext i
  obtain ⟨a, rfl⟩ := e.surjective i
  have h (f : J → ℝ) : lemma47SplitAxis I e f (e a) =
      Sum.elim (fun _ : Z ↦ (0 : ℝ)) (fun j : Sigma I ↦ f j.1) a :=
    congrArg _ (e.symm_apply_apply a)
  rw [h, h]
  cases a <;> simp

variable [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- At a wall where precisely the two indicated nonzero block values
have equal absolute values, the full real Levi is the split product
with those blocks merged. -/
def realSplitExchangeWallLeviEquiv (p q : J) (hpq : p ≠ q)
    (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
    (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|)) :
    (Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I (splitExchangeWallLabels p q hpq)) ℝ ×
      (∀ a, Matrix.GeneralLinearGroup (splitCoarseBlock I (splitExchangeWallLabels p q hpq) a) ℝ)) ≃*
      ↥(Levi (lemma47SplitAxis I e d)) := by
  let f (i : {j : J // j ≠ q}) := |d i.val|
  have hval (i : J) : (splitExchangeWallLabels p q hpq i).elim 0 f = |d i| := by
    by_cases hi : i = q
    · subst i
      simpa [splitExchangeWallLabels, f] using hpqval
    · simp [splitExchangeWallLabels, hi, f]
  let F := realSplitCoarseLeviEquiv I (splitExchangeWallLabels p q hpq) e f
    (fun i ↦ abs_pos.mpr (hd i.val)) he
  have haxis : lemma47SplitAxis I e (fun i ↦ (splitExchangeWallLabels p q hpq i).elim 0 f) =
      fun i ↦ |lemma47SplitAxis I e d i| := by
    rw [lemma47SplitAxis_abs I e d, funext hval]
  exact (F.trans (MulEquiv.subgroupCongr (congrArg (fun x ↦ Levi x) haxis))).trans
    (splitFlagSignChange_leviEquiv (lemma47SplitAxis I e d)).symm

/-- At a wall where precisely one block value vanishes, the full real
Levi is the split product with that block in the residual factor. -/
def realSplitEndWallLeviEquiv (p : J) (hp : d p = 0)
    (hd : ∀ i, i ≠ p → d i ≠ 0)
    (he : Function.Injective (fun i : {j : J // j ≠ p} ↦ |d i.val|)) :
    (Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I (splitEndWallLabels p)) ℝ ×
      (∀ a, Matrix.GeneralLinearGroup (splitCoarseBlock I (splitEndWallLabels p) a) ℝ)) ≃*
      ↥(Levi (lemma47SplitAxis I e d)) := by
  let f (i : {j : J // j ≠ p}) := |d i.val|
  have hval (i : J) : (splitEndWallLabels p i).elim 0 f = |d i| := by
    by_cases hi : i = p
    · subst i
      simp [splitEndWallLabels, hp]
    · simp [splitEndWallLabels, hi, f]
  let F := realSplitCoarseLeviEquiv I (splitEndWallLabels p) e f
    (fun i ↦ abs_pos.mpr (hd i.val i.property)) he
  have haxis : lemma47SplitAxis I e (fun i ↦ (splitEndWallLabels p i).elim 0 f) =
      fun i ↦ |lemma47SplitAxis I e d i| := by
    rw [lemma47SplitAxis_abs I e d, funext hval]
  exact (F.trans (MulEquiv.subgroupCongr (congrArg (fun x ↦ Levi x) haxis))).trans
    (splitFlagSignChange_leviEquiv (lemma47SplitAxis I e d)).symm

end ClassicalFPP.SectionFour
