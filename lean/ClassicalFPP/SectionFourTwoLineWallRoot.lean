import ClassicalFPP.SectionFourTrivialWallProduct
import ClassicalFPP.SectionFourTwoLineRotation

/-! The root group on the active axes of a signed exchange wall. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups Set

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))

local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "J₁" => (⟨p, hpq⟩ : L)
local notation "B" => (fun j : L ↦ Matrix.GeneralLinearGroup (splitCoarseBlock I C j) ℝ)
local notation "G" => Matrix.symplecticGroup (Fin n) ℝ
local notation "S" => (lemma47SplitAxis I e d)
local notation "W" => (symplecticSplitFlagParabolic S ⊓ symplecticSplitFlagParabolic (-S))

/-- The active general linear group embeds in the actual signed wall
Levi by acting as the identity on every spectator factor. -/
def realSplitExchangeWallActiveInclusion : B J₁ →* ↥W :=
  (realSplitExchangeWallLeviEquiv I e d p q hpq hd hpqval he).toMonoidHom.comp
    ((1 : B J₁ →* Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I C) ℝ).prod
      (MonoidHom.mulSingle B J₁))

theorem realSplitExchangeWallActiveInclusion_injective :
    Function.Injective (realSplitExchangeWallActiveInclusion I e d p q hpq hd hpqval he) := by
  intro A B₀ h
  have hw := (realSplitExchangeWallLeviEquiv I e d p q hpq hd hpqval he).injective h
  have ha := congrArg (fun f ↦ f.2 J₁) hw
  simpa only [MonoidHom.prod_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] using ha

/-- When the two active blocks are lines, the two-line special linear
group acts on precisely their merged coordinate space. -/
def realSplitTwoLineWallRoot
    (f : Fin 2 ≃ I p ⊕ I q) : RealCoveringGroup.RealSL 2 →* G :=
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  (W).subtype.comp ((realSplitExchangeWallActiveInclusion I e d p q hpq hd hpqval he).comp
    ((Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom).comp Matrix.SpecialLinearGroup.toGL))

theorem realSplitTwoLineWallRoot_injective (f : Fin 2 ≃ I p ⊕ I q) :
    Function.Injective (realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f) := by
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  exact Subtype.val_injective.comp
    ((realSplitExchangeWallActiveInclusion_injective I e d p q hpq hd hpqval he).comp
      ((Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ g).toMulEquiv).injective.comp
        Matrix.SpecialLinearGroup.toGL_injective))

/-- The signed wall product identifies the orthogonal intersections of
the original Levi and of its individual factors. -/
theorem realSplitExchangeWallLeviEquiv_orthogonal_iff
    (A : Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I C) ℝ) (B₀ : ∀ j, B j) :
    (realSplitExchangeWallLeviEquiv I e d p q hpq hd hpqval he (A, B₀)).val.val ∈
        Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔
      A.val ∈ Matrix.orthogonalGroup _ ℝ ∧ ∀ j, (B₀ j).val ∈ Matrix.orthogonalGroup _ ℝ := by
  unfold realSplitExchangeWallLeviEquiv
  simp only [MulEquiv.trans_apply]
  rw [← splitFlagSignChange_leviEquiv_orthogonal_iff (lemma47SplitAxis I e d)]
  simp only [MulEquiv.apply_symm_apply]
  exact realSplitCoarseLeviEquiv_orthogonal_iff I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he A B₀

/-- An orthogonal two-line rotation lies in the compact intersection of
the actual signed real wall Levi. -/
theorem realSplitTwoLineWallRoot_rotation_orthogonal
    (f : Fin 2 ≃ I p ⊕ I q) (t : ℝ) :
    (realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f (sl2Rotation t)).val ∈
      Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A : B J₁ := Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom
    (Matrix.SpecialLinearGroup.toGL (sl2Rotation t))
  change (realSplitExchangeWallLeviEquiv I e d p q hpq hd hpqval he
      (1, Pi.mulSingle J₁ A)).val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ
  rw [realSplitExchangeWallLeviEquiv_orthogonal_iff I e d p q hpq hd hpqval he]
  refine ⟨?_, fun j ↦ ?_⟩
  · change (1 : Matrix _ _ ℝ) ∈ Matrix.orthogonalGroup _ ℝ
    simp [Matrix.mem_orthogonalGroup_iff']
  · by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same, Matrix.mem_orthogonalGroup_iff']
      let U := Matrix.reindexAlgEquiv ℝ ℝ g
      let R := ((sl2Rotation t).val : Matrix (Fin 2) (Fin 2) ℝ)
      change (U R).transpose * U R = 1
      have hR : R.transpose * R = 1 := by
        rw [← Matrix.mem_orthogonalGroup_iff']
        have h := (mem_typeAGeneralLinearOrthogonalSubgroup (twoLineCompactRotation t).val).mp
          (twoLineCompactRotation t).property
        rw [twoLineCompactRotation_defining_matrix] at h
        exact h
      change U R.transpose * U R = 1
      rw [← map_mul, hR, map_one]
    · rw [Pi.mulSingle_eq_of_ne hj]
      change (1 : Matrix _ _ ℝ) ∈ Matrix.orthogonalGroup _ ℝ
      simp [Matrix.mem_orthogonalGroup_iff']

end ClassicalFPP.SectionFour

