import ClassicalFPP.SectionFourPlaneOriginalParabolic
import ClassicalFPP.RetainedLeviCoinductionStages
import ClassicalFPP.SectionFourTwoLineWallHaar
import Mathlib.Tactic.Linarith
import ClassicalFPP.SectionFourSplitFlagHaar
import ClassicalFPP.SectionFourSplitFlagCompactFactorization
import ClassicalFPP.SectionFourSplitFlagLeviCoinduction
import ClassicalFPP.CoinducedSplitQuotient
import ClassicalFPP.SectionFourTwoLineIntegralStages

/-! Transport of the two-line integral from a Levi quotient to the
original group. -/

noncomputable section

open Matrix MeasureTheory Representation Langlands.RealCoveringGroups

open scoped Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private abbrev SL₂ := RealCoveringGroup.RealSL 2

section QuotientTransport

variable {P L G V : Type*} [Group P] [Group L] [Group G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
  (D D' : Subgroup L) (ψ : P →* G) (ι : SL₂ →* L) (χ : P →* ℂˣ)
  (δ : Representation ℂ D V) (δ' : Representation ℂ D' V)

local notation "B" => D.comap q
local notation "B'" => D'.comap q
local notation "qD" => (q.comp (B).subtype).codRestrict D (fun b ↦ b.property)
local notation "qD'" => (q.comp (B').subtype).codRestrict D' (fun b ↦ b.property)
local notation "ρ" => δ.comp qD
local notation "ρ'" => δ'.comp qD'

/-- When a local two-line intertwiner on the Levi quotient is given
by its normalized integral at the identity, its inflation and
induction in stages have the same integral at every ambient point. -/
theorem twoLine_inducedLeviStageMap_apply
    (T : (coind D.subtype δ).IntertwiningMap (coind D'.subtype δ'))
    (c : V →ₗ[ℂ] V)
    (hT : ∀ f : coindV D.subtype δ, (T f).val 1 =
      c (∫ a : ℝ, f.val (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))))
    (F : coindV (ψ.comp (B).subtype) (scalarCharacterTwist (χ.comp (B).subtype) ρ))
    (g : G) :
    let T₀ := coinducedSplitQuotientMap q j hj D D' δ δ' T
    (coinducedTwistedStageMap (B).subtype (B').subtype ψ χ ρ ρ' T₀ F).val g =
      c (∫ a : ℝ, F.val (ψ (j (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))) * g)) := by
  intro T₀
  apply twoLine_inducedStageMap_apply (B).subtype (B').subtype ψ (j.comp ι) χ ρ ρ' T₀ c ?_ F g
  intro f
  change (coinducedSplitQuotientMap q j hj D D' δ δ' T f).val 1 = _
  rw [coinducedSplitQuotientMap_apply, map_one, hT]
  simp only [coinducedAlongSplitQuotient_apply, MonoidHom.comp_apply]

end QuotientTransport


section LeviSection

variable {P L G V : Type*} [Group P] [Group L] [Group G]
  [AddCommGroup V] [Module ℂ V]
  (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
  (D : Subgroup L) (ψ : P →* G) (χ : P →* ℂˣ) (δ : Representation ℂ D V)

local notation "B" => D.comap q
local notation "qD" => (q.comp (B).subtype).codRestrict D (fun b ↦ b.property)
local notation "ρ" => δ.comp qD
local notation "E" => coinducedTwistedTransitivity (B).subtype ψ χ ρ
local notation "S" => coindV (ψ.comp (B).subtype) (scalarCharacterTwist (χ.comp (B).subtype) ρ)

/-- The section on the Levi obtained by first evaluating the intermediate
induced section and then restricting to the chosen Levi section. -/
def coinducedLeviStageSection (F : S) (g : G) : coindV D.subtype δ :=
  coinducedAlongSplitQuotient q j hj D δ (((E).symm F).val g)

/-- The section on the Levi is a translated restriction of the ambient
section multiplied by the inverse intermediate character. -/
theorem coinducedLeviStageSection_apply (F : S) (g : G) (l : L) :
    (coinducedLeviStageSection q j hj D ψ χ δ F g).val l =
      (↑((χ (j l))⁻¹) : ℂ) • F.val (ψ (j l) * g) := by
  rw [coinducedLeviStageSection, coinducedAlongSplitQuotient_apply,
    coinducedTwistedTransitivity_eval (B).subtype ψ χ ρ, (E).apply_symm_apply F]

/-- A compact-finite ambient section gives a compact-finite section on the
Levi whenever its local compact translations correspond to the ambient
compact translations at the point of evaluation. -/
theorem coinducedLeviStageSection_mem_kFiniteVectors
    {KL KG : Type*} [Group KL] [Group KG]
    (kL : KL →* L) (kG : KG →* G) (r : KL →* KG) (g : G)
    (hk : ∀ k, ψ (j (kL k)) * g = g * kG (r k))
    (hχ : ∀ k, χ (j (kL k)) = 1)
    (F : S) (hF : F ∈ kFiniteVectors ((coind (ψ.comp (B).subtype)
      (scalarCharacterTwist (χ.comp (B).subtype) ρ)).comp kG)) :
    coinducedLeviStageSection q j hj D ψ χ δ F g ∈ kFiniteVectors ((coind D.subtype δ).comp kL) := by
  let π : Representation ℂ G S := coind (ψ.comp (B).subtype) (scalarCharacterTwist (χ.comp (B).subtype) ρ)
  let E₀ := coinducedAlongSplitQuotient q j hj D δ
  let eval : coindV ψ (scalarCharacterTwist χ (coind (B).subtype ρ)) →ₗ[ℂ] coindV (B).subtype ρ :=
    { toFun := fun f ↦ f.val g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : Representation.IntertwiningMap (π.comp (kG.comp r)) ((coind D.subtype δ).comp kL) :=
    { toLinearMap := E₀.toLinearEquiv.toLinearMap.comp (eval.comp (E).symm.toLinearEquiv.toLinearMap)
      isIntertwining' := fun k ↦ by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext l
        change (coinducedLeviStageSection q j hj D ψ χ δ (π (kG (r k)) f) g).val l =
          (coinducedLeviStageSection q j hj D ψ χ δ f g).val (l * kL k)
        simp only [coinducedLeviStageSection_apply]
        rw [map_mul j, map_mul χ, hχ, mul_one, map_mul ψ, mul_assoc, hk, ← mul_assoc]
        rfl }
  obtain ⟨U, hUF, hU⟩ := hF
  let U₀ : Subrepresentation (π.comp (kG.comp r)) :=
    { toSubmodule := U.toSubmodule
      apply_mem_toSubmodule := fun k _ hx ↦ U.apply_mem_toSubmodule (r k) hx }
  exact map_mem_kFiniteVectors T ⟨U₀, hUF, hU⟩


end LeviSection

section IntegralOnDomain

variable {P L G V : Type*} [Group P] [Group L] [Group G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (q : P →* L) (j : L →* P) (hj : Function.LeftInverse q j)
  (D : Subgroup L) (ψ : P →* G) (ι : SL₂ →* L) (χ : P →* ℂˣ)
  (δ : Representation ℂ D V)

local notation "B" => D.comap q
local notation "qD" => (q.comp (B).subtype).codRestrict D (fun b ↦ b.property)
local notation "ρ" => δ.comp qD
local notation "u" => fun a : ℝ ↦ twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)

/-- A smooth ambient section restricts to a smooth local section under
the Levi inclusion and the inverse intermediate character. -/
theorem coinducedLeviStageSection_contMDiff
    {EL EG HL HG : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HL] [TopologicalSpace HG]
    [TopologicalSpace L] [TopologicalSpace G] [ChartedSpace HL L] [ChartedSpace HG G]
    {IL : ModelWithCorners ℝ EL HL} {IG : ModelWithCorners ℝ EG HG} [LieGroup IG ∞ G]
    (hι : ContMDiff IL IG ∞ (ψ.comp j))
    (hχ : ContMDiff IL 𝓘(ℝ, ℂ) ∞ (fun l : L ↦ (↑((χ (j l))⁻¹) : ℂ)))
    (F : coindV (ψ.comp (B).subtype) (scalarCharacterTwist (χ.comp (B).subtype) ρ))
    (hF : ContMDiff IG 𝓘(ℝ, V) ∞ F.val) (g : G) :
    ContMDiff IL 𝓘(ℝ, V) ∞ (coinducedLeviStageSection q j hj D ψ χ δ F g).val := by
  have h : (coinducedLeviStageSection q j hj D ψ χ δ F g).val =
      fun l ↦ (↑((χ (j l))⁻¹) : ℂ) • F.val (ψ (j l) * g) :=
    funext (coinducedLeviStageSection_apply q j hj D ψ χ δ F g)
  rw [h]
  let m : ℂ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℂ
  exact (m.contMDiff.comp hχ).clm_apply (hF.comp (contMDiff_mul_right.comp hι))

omit [IsScalarTower ℝ ℂ V] in
/-- An integral formula on a subspace of Levi sections, such as the smooth
compact-finite sections, evaluates on the restricted ambient section by
the same opposite-unipotent integral in the original group. -/
theorem twoLine_leviStageIntegral_of_localDomain
    (W : Submodule ℂ (coindV D.subtype δ)) (A : W →ₗ[ℂ] V) (c : V →ₗ[ℂ] V)
    (hA : ∀ f : W, A f = c (∫ a : ℝ, f.val.val (ι (u a))))
    (F : coindV (ψ.comp (B).subtype) (scalarCharacterTwist (χ.comp (B).subtype) ρ))
    (g : G) (hg : coinducedLeviStageSection q j hj D ψ χ δ F g ∈ W) :
    A ⟨coinducedLeviStageSection q j hj D ψ χ δ F g, hg⟩ =
      c (∫ a : ℝ, F.val (ψ (j (ι (u a))) * g)) := by
  rw [hA]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  rw [coinducedLeviStageSection_apply,
    show χ (j (ι (u a))) = 1 from twoLine_character_oppositeUnipotent_rotation (χ.comp (j.comp ι)) a,
    inv_one, Units.val_one, one_smul]

end IntegralOnDomain


/-- A matrix coefficient of a symplectic element on two signed axes
is the corresponding positive-axis coefficient after the compact sign
conjugation, multiplied by the two signs of the chosen axes. -/
theorem splitFlagSignChange_conj_entry {A : Type} [Fintype A] [DecidableEq A]
    (ε : A → Bool) (g : Matrix.symplecticGroup A ℝ) (i j : A) :
    let u (k : A) : A ⊕ A := if ε k then .inr k else .inl k
    let s (k : A) : ℝ := if ε k then -1 else 1
    g.val (u i) (u j) = (s i * s j) *
      (MulAut.conj (splitFlagSignChange ε) g).val (.inl i) (.inl j) := by
  intro u s
  let Q := splitFlagSignChange ε
  let H := MulAut.conj Q g
  have hrow (k : A ⊕ A) : Q.val (.inl i) k = if k = u i then s i else 0 := by
    rcases k with k | k
    all_goals
      by_cases hk : k = i
      · subst k
        cases h : ε i <;> simp [Q, splitFlagSignChange, splitFlagSignChangeMatrix, u, s, h, Matrix.fromBlocks]
      · cases h : ε i <;> simp [Q, splitFlagSignChange, splitFlagSignChangeMatrix, u, s, h,
          Matrix.fromBlocks, Matrix.diagonal_apply, hk, Ne.symm hk]
  have hcol (k : A ⊕ A) : Q.val k (u j) = if k = .inl j then s j else 0 := by
    rcases k with k | k
    all_goals
      by_cases hk : k = j
      · subst k
        cases h : ε j <;> simp [Q, splitFlagSignChange, splitFlagSignChangeMatrix, u, s, h, Matrix.fromBlocks]
      · cases h : ε j <;> simp [Q, splitFlagSignChange, splitFlagSignChangeMatrix, u, s, h,
          Matrix.fromBlocks, Matrix.diagonal_apply, hk, Ne.symm hk]
  have he : Q * g = H * Q := by
    change _ = (Q * g * Q⁻¹) * Q
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have h := congrArg (fun T : Matrix.symplecticGroup A ℝ ↦ T.val (.inl i) (u j)) he
  change (Q.val * g.val) (.inl i) (u j) = (H.val * Q.val) (.inl i) (u j) at h
  have hl : (Q.val * g.val) (.inl i) (u j) = s i * g.val (u i) (u j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (u i)]
    · rw [hrow, if_pos rfl]
    · intro k _ hk
      rw [hrow, if_neg hk, zero_mul]
    · simp
  have hr : (H.val * Q.val) (.inl i) (u j) = H.val (.inl i) (.inl j) * s j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (.inl j)]
    · rw [hcol, if_pos rfl]
    · intro k _ hk
      rw [hcol, if_neg hk, mul_zero]
    · simp
  rw [hl, hr] at h
  change g.val (u i) (u j) = (s i * s j) * H.val (.inl i) (.inl j)
  cases hi : ε i <;> cases hj : ε j <;> simp [s, hi, hj] at h ⊢ <;> linarith

section CoarseMatrix

variable {Z J L : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (φ : J → Option L) (e : Z ⊕ Sigma I ≃ Fin n)

local notation "Z₀" => splitCoarseResidual (Z := Z) I φ
local notation "B" => splitCoarseBlock I φ
local notation "E" => ((splitCoarseAxisEquiv I φ).trans e)

/-- Matrix coefficients on a positive graded quotient in the defining
representation are the entries of the corresponding general linear factor. -/
theorem realSplitCoarseLeviEquiv_positive_entry
    (d : L → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (g : ∀ j, Matrix.GeneralLinearGroup (B j) ℝ) (j : L) (u v : B j) :
    (realSplitCoarseLeviEquiv I φ e d hd he (1, g)).val.val
      (.inl (E (.inr ⟨j,u⟩))) (.inl (E (.inr ⟨j,v⟩))) = (g j).val u v := by
  let M := (lemma47SplitLeviEquiv B d hd he ((1 : Matrix.symplecticGroup Z₀ ℝ), g)).val.val
  let f := Equiv.sumCongr E E
  let c := Equiv.sumSumSumComm Z₀ (Sigma B) Z₀ (Sigma B)
  have hm : Matrix.reindex c c M = Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
        (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))) :=
    lemma47SplitLeviEquiv_matrix B d hd he (1 : Matrix.symplecticGroup Z₀ ℝ) g
  let a : (Z₀ ⊕ Sigma B) ⊕ (Z₀ ⊕ Sigma B) := .inl (.inr ⟨j, u⟩)
  let b : (Z₀ ⊕ Sigma B) ⊕ (Z₀ ⊕ Sigma B) := .inl (.inr ⟨j, v⟩)
  have h := congrArg (fun T ↦ T (c a) (c b)) hm
  change Matrix.reindex c c M (c a) (c b) =
    Matrix.blockDiagonal' (fun j ↦ (g j).val) ⟨j, u⟩ ⟨j, v⟩ at h
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal'_apply_eq] at h
  change Matrix.reindex f f M (f a) (f b) = _
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

end CoarseMatrix

section ExchangeWallGL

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


/-- Reindex the active block of an exchange wall by its original axes. -/
def realSplitExchangeWallAxes {r : ℕ} (f : Fin r ≃ I p ⊕ I q) (i : Fin r) : Fin n :=
  E (.inr ⟨J₁, (splitExchangeWallActiveBlockEquiv I p q hpq).symm (f i)⟩)

/-- Use the positive eigenspaces of the signed coarser grading. -/
def realSplitExchangeWallSignedAxis {r : ℕ}
    (f : Fin r ≃ I p ⊕ I q) (i : Fin r) : Fin n ⊕ Fin n :=
  let a := realSplitExchangeWallAxes I e p q hpq f i
  if ε a then .inr a else .inl a

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Flag" => symplecticSplitFlagParabolic
local notation "WallLevi" => (Flag S ⊓ Flag (-S))

/-- The active general linear group in its given defining coordinates,
embedded in the original signed wall Levi. -/
def realSplitExchangeWallGL {r : ℕ} (f : Fin r ≃ I p ⊕ I q) :
    Matrix.GeneralLinearGroup (Fin r) ℝ →* ↥WallLevi :=
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  (realSplitExchangeWallActiveInclusion I e d p q hpq hd hpqval he).comp
    (Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom)

local notation "ax[" f "]" => realSplitExchangeWallAxes I e p q hpq f
local notation "sx[" f "]" => realSplitExchangeWallSignedAxis I e d p q hpq f
local notation "F[" f "]" => realSplitExchangeWallGL I e d p q hpq hd hpqval he f

/-- The original defining entries on the active signed axes are obtained
by conjugating the active matrix by the diagonal matrix of axis signs. -/
theorem realSplitExchangeWallGL_signed_entry {r : ℕ} (f : Fin r ≃ I p ⊕ I q)
    (A : Matrix.GeneralLinearGroup (Fin r) ℝ) (i j : Fin r) :
    let sgn (i : Fin r) := if S (ax[f] i) < 0 then (-1 : ℝ) else 1
    (F[f] A).val.val (sx[f] i) (sx[f] j) = (sgn i * sgn j) * A.val i j := by
  intro sgn
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let X : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom A
  let gb := Pi.mulSingle (M := fun j : L ↦ Matrix.GeneralLinearGroup (B j) ℝ) J₁ X
  let Y := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, gb)
  have hY : MulAut.conj (splitFlagSignChange ε) (F[f] A).val = Y.val := by
    change ((splitFlagSignChange_leviEquiv S) ((splitFlagSignChange_leviEquiv S).symm _)).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hentry := realSplitCoarseLeviEquiv_positive_entry I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he gb J₁ (g i) (g j)
  change Y.val.val (.inl (ax[f] i)) (.inl (ax[f] j)) = (gb J₁).val (g i) (g j) at hentry
  simp only [gb, Pi.mulSingle_eq_same] at hentry
  change Y.val.val (.inl (ax[f] i)) (.inl (ax[f] j)) = Matrix.reindex g g A.val (g i) (g j) at hentry
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hentry
  have hx := splitFlagSignChange_conj_entry ε (F[f] A).val (ax[f] i) (ax[f] j)
  dsimp only at hx
  rw [hY, hentry] at hx
  by_cases hi : S (ax[f] i) < 0 <;> by_cases hj : S (ax[f] j) < 0 <;>
    simpa [realSplitExchangeWallSignedAxis, sgn, hi, hj] using hx

/-- A block triangular matrix in the active coordinates belongs to the
refined parabolic in the original signed wall Levi. -/
theorem realSplitExchangeWallGL_mem_refinedParabolic {r : ℕ} (f : Fin r ≃ I p ⊕ I q)
    (x : Fin n → ℝ) (A : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hA : A.val.BlockTriangular (fun i ↦ -w x (sx[f] i))) :
    (F[f] A).val ∈ Flag x := by
  let y (i : Fin n) := if ε i then -x i else x i
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let X : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom A
  let Y := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, Pi.mulSingle J₁ X)
  have hY : Y.val ∈ Flag y := by
    apply realSplitCoarseLeviEquiv_mem_refinedParabolic I C e _ _ _ y
    intro j
    by_cases hj : j = J₁
    · subst j
      rw [Pi.mulSingle_eq_same]
      change (Matrix.reindex g g A.val).BlockTriangular _
      rw [Matrix.blockTriangular_reindex_iff]
      intro i j hij
      have heq (k : Fin r) : w x (sx[f] k) = y (ax[f] k) := by
        by_cases hk : S (ax[f] k) < 0 <;>
          simp [realSplitExchangeWallSignedAxis, OrdinaryInduction.splitDiagonalWeights, y, hk]
      change -y (ax[f] j) < -y (ax[f] i) at hij
      exact hA (by simpa only [heq] using hij)
    · rw [Pi.mulSingle_eq_of_ne hj, Units.val_one]
      exact Matrix.blockTriangular_one
  apply (splitFlagSignChange_conjugation_mem_parabolic ε x (F[f] A).val).mp
  have hX : MulAut.conj (splitFlagSignChange ε) (F[f] A).val = Y.val := by
    change ((splitFlagSignChange_leviEquiv S)
      ((splitFlagSignChange_leviEquiv S).symm _)).val = Y.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  exact hX.symm ▸ hY

/-- The original plane-and-line relative parabolic contains the absolute
determinant and determinant-sign inducing factors in their prescribed
three-dimensional coordinates. -/
def realSplitPlaneLineWallRelativeInclusion (f : Fin 3 ≃ I p ⊕ I q) (x : Fin n → ℝ)
    (horder : ∀ i j, RealPlane.planeRealWeights i < RealPlane.planeRealWeights j ↔
      w x (sx[f] i) < w x (sx[f] j)) :
    RealPlane.planeRealParabolicGroup →* ↥((Flag x).comap (WallLevi).subtype) :=
  ((F[f]).comp RealPlane.planeRealParabolicGroup.subtype).codRestrict _ (fun A ↦ by
    change (F[f] A.val).val ∈ Flag x
    apply realSplitExchangeWallGL_mem_refinedParabolic
    intro i j h
    exact A.property (neg_lt_neg ((horder i j).mpr (neg_lt_neg_iff.mp h))))

end ExchangeWallGL

section StageInjectivity

variable {P L G K KL V V' : Type*} [Group P] [Group L] [Group G] [Group K] [Group KL]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (r : P →* L) (j : L →* P) (hj : Function.LeftInverse r j) (ψ : P →* G)
  (kG : K →* G) (kL : KL →* L) (i : KL →* K)
  (hi : ∀ k, ψ (j (kL k)) = kG (i k))
  (D D' : Subgroup L) (δ : Representation ℂ D V) (δ' : Representation ℂ D' V')
  (χ : P →* ℂˣ) (hχ : ∀ k, χ (j (kL k)) = 1)

local notation "ρ" => scalarCharacterTwist χ ((coind D.subtype δ).comp r)
local notation "π" => (coind D.subtype δ).comp kL
local notation "π'" => (coind D'.subtype δ').comp kL

include j hj i hi hχ in
/-- Taking the value in the intermediate Levi representation at the
identity sends an ambient compact multiplicity map to a local compact
multiplicity map for the restricted compact type. -/
def coinducedLeviStage_localMultiplicity
    {U : Type*} [AddCommGroup U] [Module ℂ U] (τ : Representation ℂ K U)
    (W : Subrepresentation π)
    (f : τ.IntertwiningMap ((coind ψ ρ).comp kG)) (hf : ∀ v, (f v).val 1 ∈ W) :
    IntertwiningMap (τ.comp i) W.toRepresentation where
  toLinearMap :=
    { toFun := fun v ↦ ⟨(f v).val 1, hf v⟩
      map_add' := fun v w ↦ by
        apply Subtype.ext
        change (f (v + w)).val 1 = (f v).val 1 + (f w).val 1
        exact congrArg (fun F : coindV ψ ρ ↦ F.val (1 : G)) (map_add f v w)
      map_smul' := fun z v ↦ by
        apply Subtype.ext
        change (f (z • v)).val 1 = z • (f v).val 1
        exact congrArg (fun F : coindV ψ ρ ↦ F.val (1 : G)) (map_smul f z v) }
  isIntertwining' l := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have h := congrArg (fun F : coindV ψ ρ ↦ F.val (1 : G))
      (f.isIntertwining τ ((coind ψ ρ).comp kG) (i l) v)
    change (f (τ (i l) v)).val 1 = (f v).val (1 * kG (i l)) at h
    change (f (τ (i l) v)).val 1 = π l ((f v).val 1)
    rw [h, one_mul, ← hi, ← mul_one (ψ (j (kL l))), (f v).property]
    change (χ (j (kL l)) : ℂ) • coind D.subtype δ (r (j (kL l))) ((f v).val 1) =
      coind D.subtype δ (kL l) ((f v).val 1)
    rw [hχ, Units.val_one, one_smul, hj]

include j hj i hi hχ in
/-- Injectivity on the multiplicity of the restricted compact type
implies injectivity on the ambient compact multiplicity. The ambient
operator may be defined only on the represented subspace of sections. -/
theorem coinducedLeviStage_multiplicity_injective_of_localMultiplicity
    (W : Subrepresentation π) (A : W.toRepresentation.IntertwiningMap π')
    (hD' : ∀ l : L, ∃ d : D', ∃ k : KL, d.val * kL k = l)
    (hP : ∀ g : G, ∃ p : P, ∃ k : K, ψ p * kG k = g)
    {U X X' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup X'] [Module ℂ X']
    (τ : Representation ℂ K U) (σ : Representation ℂ K X) (σ' : Representation ℂ K X')
    (e : σ.IntertwiningMap ((coind ψ ρ).comp kG)) (he : Function.Injective e)
    (hA : Function.Injective (fun f : IntertwiningMap (τ.comp i) W.toRepresentation ↦ A.comp f))
    (T : σ.IntertwiningMap σ') (ε : X' → V')
    (hW : ∀ (f : τ.IntertwiningMap σ) v, (e (f v)).val 1 ∈ W)
    (hT : ∀ (f : τ.IntertwiningMap σ) v,
      ε (T (f v)) = (A ⟨(e (f v)).val 1, hW f v⟩).val 1) :
    Function.Injective (fun f : τ.IntertwiningMap σ ↦ T.comp f) := by
  intro f g hfg
  let R (u : τ.IntertwiningMap σ) := coinducedLeviStage_localMultiplicity
    r j hj ψ kG kL i hi D δ χ hχ τ W (e.comp u) (hW u)
  have hR : R f = R g := by
    apply hA
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext l
    obtain ⟨d, k, rfl⟩ := hD' l
    have hk (u : τ.IntertwiningMap σ) :
        (A (R u v)).val (kL k) = ε (T (u (τ (i k) v))) := by
      have H := congrArg (fun x : coindV D'.subtype δ' ↦ x.val 1)
        ((A.comp (R u)).isIntertwining (τ.comp i) π' k v)
      change (A (R u (τ (i k) v))).val 1 = (A (R u v)).val (1 * kL k) at H
      rw [one_mul] at H
      exact H.symm.trans (hT u (τ (i k) v)).symm
    change (A (R f v)).val (D'.subtype d * kL k) = (A (R g v)).val (D'.subtype d * kL k)
    rw [(A (R f v)).property, (A (R g v)).property, hk, hk]
    exact congrArg (fun u : τ.IntertwiningMap σ' ↦ δ' d (ε (u (τ (i k) v)))) hfg
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply he
  apply Subtype.ext
  funext x
  obtain ⟨p, k, rfl⟩ := hP x
  have hk (u : τ.IntertwiningMap σ) :
      (e (u v)).val (kG k) = ((R u (τ k v) : W.toSubmodule) : coindV D.subtype δ) := by
    have H := congrArg (fun F : coindV ψ ρ ↦ F.val (1 : G))
      ((e.comp u).isIntertwining τ ((coind ψ ρ).comp kG) k v)
    change (e (u (τ k v))).val 1 = (e (u v)).val (1 * kG k) at H
    change (e (u v)).val (kG k) = (e (u (τ k v))).val 1
    simpa only [one_mul] using H.symm
  change (e (f v)).val (ψ p * kG k) = (e (g v)).val (ψ p * kG k)
  rw [(e (f v)).property, (e (g v)).property, hk, hk, hR]

end StageInjectivity

section NormalizedStageIntegral

variable {P L G V U : Type*} [Group P] [Group L] [Group G] [MeasurableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  (r : P →* L) (j : L →* P) (hj : Function.LeftInverse r j) (ψ : P →* G)
  (D : Subgroup L) (δ : Representation ℂ D V) (χ : P →* ℂˣ)
  (m : Measure U) (a : U → L) (hχ : ∀ t, χ (j (a t)) = 1)

include hj hχ in
/-- Evaluation at the intermediate identity identifies the two
integrals when the intermediate normalization is trivial on the
representatives of integration. -/
theorem normalizedInflated_integral_eq
    (F : coindV ψ (scalarCharacterTwist χ ((coind D.subtype δ).comp r)))
    (f : G → V) (hf : ∀ g, f g = (F.val g).val 1) (g : G) :
    (∫ t, (F.val g).val (a t) ∂m) = ∫ t, f (ψ (j (a t)) * g) ∂m := by
  apply integral_congr_ae
  filter_upwards with t
  have h := congrArg (fun w : coindV D.subtype δ ↦ w.val 1) (F.property (j (a t)) g)
  change (F.val (ψ (j (a t)) * g)).val 1 =
    (χ (j (a t)) : ℂ) • (F.val g).val (1 * r (j (a t))) at h
  rw [hχ, Units.val_one, one_smul, one_mul, hj] at h
  exact h.symm.trans (hf _).symm

end NormalizedStageIntegral

section IntegralMultiplicity

variable {P L G K KL V V' U X X' N : Type*} [MeasurableSpace N] [Group P] [Group L] [Group G] [Group K] [Group KL]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  (r : P →* L) (j : L →* P) (hj : Function.LeftInverse r j) (ψ : P →* G)
  (kG : K →* G) (kL : KL →* L) (i : KL →* K) (hi : ∀ k, ψ (j (kL k)) = kG (i k))
  (D D' : Subgroup L) (δ : Representation ℂ D V) (δ' : Representation ℂ D' V')
  (χ : P →* ℂˣ) (hχ : ∀ k, χ (j (kL k)) = 1)
  (m : Measure N) (a : N → L) (ha : ∀ t, χ (j (a t)) = 1)

local notation "ρ" => scalarCharacterTwist χ ((coind D.subtype δ).comp r)
local notation "π" => (coind D.subtype δ).comp kL
local notation "π'" => (coind D'.subtype δ').comp kL

include hj hi hχ ha in
/-- The same normalized integral on the restricted Levi sections
and on the ambient sections transports compact-multiplicity injectivity
from the Levi to the ambient group. -/
theorem normalizedStageMultiplicity_injective
    (W : Subrepresentation π) (A : W.toRepresentation.IntertwiningMap π')
    (hD' : ∀ l : L, ∃ d : D', ∃ k : KL, d.val * kL k = l)
    (hP : ∀ g : G, ∃ p : P, ∃ k : K, ψ p * kG k = g)
    (τ : Representation ℂ K U) (σ : Representation ℂ K X) (σ' : Representation ℂ K X')
    (e : σ.IntertwiningMap ((coind ψ ρ).comp kG)) (he : Function.Injective e)
    (hA : Function.Injective (fun f : IntertwiningMap (τ.comp i) W.toRepresentation ↦ A.comp f))
    (T : σ.IntertwiningMap σ') (ε : X' → V') (b : V →ₗ[ℂ] V')
    (hW : ∀ (f : τ.IntertwiningMap σ) v, (e (f v)).val 1 ∈ W)
    (hlocal : ∀ F : W.toSubmodule, (A F).val 1 = b (∫ t, F.val.val (a t) ∂m))
    (hambient : ∀ x : X, ε (T x) = b (∫ t, ((e x).val (ψ (j (a t)))).val 1 ∂m)) :
    Function.Injective (fun f : τ.IntertwiningMap σ ↦ T.comp f) := by
  apply coinducedLeviStage_multiplicity_injective_of_localMultiplicity
    r j hj ψ kG kL i hi D D' δ δ' χ hχ W A hD' hP τ σ σ' e he hA T ε hW
  intro f v
  rw [hambient, hlocal]
  congr 1
  have h := normalizedInflated_integral_eq r j hj ψ D δ χ m a ha (e (f v))
    (fun g ↦ ((e (f v)).val g).val 1) (fun _ ↦ rfl) 1
  simpa only [mul_one] using h.symm

end IntegralMultiplicity

section OriginalWall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q)

local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "s" => lemma47SplitAxis I e d
local notation "Φ" => realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f
local notation "Flag" => symplecticSplitFlagParabolic

/-- The two-line group lies in the merged Levi, with its original
defining symplectic matrix as the underlying inclusion. -/
def realSplitTwoLineWallMergedLeviRoot (y : Fin n → ℝ)
    (htie : (if decide (s (ax 1) < 0) then -y (ax 1) else y (ax 1)) =
      (if decide (s (ax 0) < 0) then -y (ax 0) else y (ax 0))) :
    SL₂ →* ↥(Flag y ⊓ Flag (-y)) := by
  have h (i : Fin 2) :
      (if decide (s (ax i) < 0) then -(-y) (ax i) else (-y) (ax i)) =
        -(if decide (s (ax i) < 0) then -y (ax i) else y (ax i)) := by
    by_cases hi : s (ax i) < 0 <;> simp [hi]
  have htie' : (if decide (s (ax 1) < 0) then -(-y) (ax 1) else (-y) (ax 1)) =
      (if decide (s (ax 0) < 0) then -(-y) (ax 0) else (-y) (ax 0)) := by
    rw [h 1, h 0, htie]
  exact (Φ).codRestrict _ (fun g ↦
    ⟨realSplitTwoLineWallRoot_mem_mergedParabolic I e d p q hpq hd hpqval he f y htie g,
      realSplitTwoLineWallRoot_mem_mergedParabolic I e d p q hpq hd hpqval he f (-y) htie' g⟩)

/-- Under the Levi section, each two-line representative has the same
ambient symplectic matrix. -/
theorem realSplitTwoLineWallMergedLeviRoot_subtype (y : Fin n → ℝ)
    (htie : (if decide (s (ax 1) < 0) then -y (ax 1) else y (ax 1)) =
      (if decide (s (ax 0) < 0) then -y (ax 0) else y (ax 0))) :
    (Flag y ⊓ Flag (-y)).subtype.comp
      (realSplitTwoLineWallMergedLeviRoot I e d p q hpq hd hpqval he f y htie) = Φ := rfl

/-- Reversing the order of the two active axes carries the upper
unipotent matrix to the lower unipotent matrix with the same parameter. -/
theorem realSplitTwoLineWallRoot_swapAxes_unipotent (t : ℝ) :
    realSplitTwoLineWallRoot I e d p q hpq hd hpqval he
      ((Equiv.swap (0 : Fin 2) 1).trans f) (sl2Unipotent t) =
    realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f (twoLineOppositeUnipotent t) := by
  let swap := Equiv.swap (0 : Fin 2) 1
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A := splitCoarseBlock I (splitExchangeWallLabels p q hpq) (⟨p, hpq⟩ : {j : J // j ≠ q})
  let ι : Matrix.GeneralLinearGroup A ℝ →* Matrix.symplecticGroup (Fin n) ℝ :=
    (symplecticSplitFlagParabolic (lemma47SplitAxis I e d) ⊓
      symplecticSplitFlagParabolic (-(lemma47SplitAxis I e d))).subtype.comp
        (realSplitExchangeWallActiveInclusion I e d p q hpq hd hpqval he)
  apply congrArg ι
  apply Units.ext
  change Matrix.reindex (swap.trans g) (swap.trans g) (sl2Unipotent t).val =
    Matrix.reindex g g (twoLineOppositeUnipotent t).val
  have hu : Matrix.reindex swap swap (sl2Unipotent t).val = (twoLineOppositeUnipotent t).val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swap, Matrix.reindex_apply, Equiv.swap_apply_def, sl2Unipotent,
        Matrix.SpecialLinearGroup.transvection_coe, twoLineOppositeUnipotent, Matrix.single]
  have hh := congrArg (fun E : Matrix (Fin 2) (Fin 2) ℝ ≃ Matrix A A ℝ ↦ E (sl2Unipotent t).val)
    (Matrix.reindex_trans swap swap g g)
  change Matrix.reindex g g (Matrix.reindex swap swap (sl2Unipotent t).val) = _ at hh
  rw [hu] at hh
  exact hh.symm

local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "L" => {j : J // j ≠ q}
local notation "C" => splitExchangeWallLabels p q hpq
local notation "J₁" => (⟨p, hpq⟩ : L)
local notation "B" => splitCoarseBlock I C
local notation "u" => realSplitTwoLineWallSignedAxis I e d p q hpq f
local notation "ε" => fun i ↦ decide (s i < 0)
local notation "sgn" => fun i : Fin 2 ↦ if s (ax i) < 0 then (-1 : ℝ) else 1

/-- In the prescribed signed axes the embedded two-line matrix has the
original two-line entries, multiplied by the signs of the two axes. -/
theorem realSplitTwoLineWallRoot_signed_entry (h : SL₂) (i j : Fin 2) :
    (Φ h).val (u i) (u j) = (sgn i * sgn j) * h.val i j := by
  let g := f.trans (splitExchangeWallActiveBlockEquiv I p q hpq).symm
  let A : Matrix.GeneralLinearGroup (B J₁) ℝ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ g).toMonoidHom (Matrix.SpecialLinearGroup.toGL h)
  let gB := Pi.mulSingle (M := fun k : L ↦ Matrix.GeneralLinearGroup (B k) ℝ) J₁ A
  let M := realSplitCoarseLeviEquiv I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he (1, gB)
  have hM : MulAut.conj (splitFlagSignChange ε) (Φ h) = M.val := by
    change ((splitFlagSignChange_leviEquiv s) ((splitFlagSignChange_leviEquiv s).symm _)).val = M.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hentry := realSplitCoarseLeviEquiv_positive_entry I C e (fun j : L ↦ |d j.val|)
    (fun j ↦ abs_pos.mpr (hd j.val)) he gB J₁ (g i) (g j)
  change M.val.val (.inl (ax i)) (.inl (ax j)) = (gB J₁).val (g i) (g j) at hentry
  simp only [gB, Pi.mulSingle_eq_same] at hentry
  change M.val.val (.inl (ax i)) (.inl (ax j)) = Matrix.reindex g g h.val (g i) (g j) at hentry
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hentry
  have hx := splitFlagSignChange_conj_entry ε (Φ h) (ax i) (ax j)
  dsimp only at hx
  rw [hM, hentry] at hx
  by_cases hi : s (ax i) < 0 <;> by_cases hj : s (ax j) < 0 <;>
    simpa [realSplitTwoLineWallSignedAxis, hi, hj] using hx

/-- The lower unipotent element belongs to the radical whenever its
signed target axis has higher grade than its source axis. -/
theorem realSplitTwoLineWall_oppositeUnipotent_mem_radical (z : Fin n → ℝ)
    (horder : swt z (u 0) < swt z (u 1)) (t : ℝ) :
    ∃ hz : Φ (twoLineOppositeUnipotent t) ∈ symplecticSplitFlagParabolic z,
      splitFlagLeviRetraction z ⟨Φ (twoLineOppositeUnipotent t), hz⟩ = 1 := by
  let f' := (Equiv.swap (0 : Fin 2) 1).trans f
  let ax' := realSplitTwoLineWallAxes I e p q hpq f'
  have horder' : (if decide (s (ax' 1) < 0) then -z (ax' 1) else z (ax' 1)) <
      (if decide (s (ax' 0) < 0) then -z (ax' 0) else z (ax' 0)) := by
    rw [← realSplitTwoLineWallSignedAxis_grade I e d p q hpq f' z 1,
      ← realSplitTwoLineWallSignedAxis_grade I e d p q hpq f' z 0]
    change swt z (u (Equiv.swap (0 : Fin 2) 1 1)) < swt z (u (Equiv.swap (0 : Fin 2) 1 0))
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using horder
  let b := realSplitTwoLineWallBorel I e d p q hpq hd hpqval he f' z horder'.le (twoLineBorelUnipotent t)
  have hb : b.val = Φ (twoLineOppositeUnipotent t) := by
    change realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f' (sl2Unipotent t) = _
    exact realSplitTwoLineWallRoot_swapAxes_unipotent I e d p q hpq hd hpqval he f t
  rw [← hb]
  exact ⟨b.property, realSplitTwoLineWallBorel_upperUnipotent_leviRetraction I e d p q hpq hd
    hpqval he f' z horder' t⟩

/-- At an adjacent two-line exchange, the intersection defining the
ordinary intertwining integral is the image of the original embedded
lower unipotent group. The reflected flag has the same split Levi. -/
theorem realSplitTwoLineWall_exists_adjacentIntegralSubgroup (x : Fin n → ℝ)
    (hq : 0 < swt x (u 1)) (hqp : swt x (u 1) < swt x (u 0))
    (hadj : ∀ i, swt x (u 1) ≤ swt x i → swt x i ≤ swt x (u 0) → i = u 1 ∨ i = u 0) :
    let parabolic := @symplecticSplitFlagParabolic (Fin n) _ _
    ∃ y a : Fin n → ℝ, swt a (u 1) = swt a (u 0) ∧
      (∀ i j, swt a i < swt a j → swt x i < swt x j ∧ swt y i < swt y j) ∧
      parabolic x ⊓ parabolic (-x) = parabolic y ⊓ parabolic (-y) ∧
      (∀ t : ℝ, (Φ (twoLineOppositeUnipotent t)).val =
        1 + ((sgn 1 * sgn 0) * t) • symplecticMatrixRootVector (u 1) (u 0)) ∧
      ∀ g : Matrix.symplecticGroup (Fin n) ℝ,
        (∃ hx : g ∈ parabolic (-x), ∃ hy : g ∈ parabolic y,
          splitFlagLeviRetraction (-x) ⟨g, hx⟩ = 1 ∧ splitFlagLeviRetraction y ⟨g, hy⟩ = 1) ↔
        ∃ t : ℝ, Φ (twoLineOppositeUnipotent t) = g := by
  intro parabolic
  have hbase (k : Fin 2) : Sum.elim id id (u k) = ax k := by
    unfold realSplitTwoLineWallSignedAxis
    split <;> rfl
  have hb : Sum.elim id id (u 0) ≠ Sum.elim id id (u 1) := by
    rw [hbase, hbase]
    exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (realSplitTwoLineWallAxes_injective I e p q hpq f h)
  have hne : u 1 ≠ u 0 := fun h ↦ hb (congrArg (Sum.elim id id) h.symm)
  obtain ⟨y, a, htie, hmono, hy, hLevi, hgeom⟩ :=
    exists_twoLine_adjacentRadicalIntersection x (u 0) (u 1) hb hq hqp hadj
  have hn (i : Fin n ⊕ Fin n) : swt (-x) i = -swt x i := by
    cases i <;> simp [OrdinaryInduction.splitDiagonalWeights]
  have hx : swt (-x) (u 0) < swt (-x) (u 1) := by
    simpa only [hn] using neg_lt_neg hqp
  let α := sgn 1 * sgn 0
  let R := symplecticMatrixRootVector (u 1) (u 0)
  have hα : α * α = 1 := by dsimp only [α]; split_ifs <;> norm_num
  have hmatrix (t : ℝ) : (Φ (twoLineOppositeUnipotent t)).val = 1 + (α * t) • R := by
    obtain ⟨h₁, h₁₀⟩ := realSplitTwoLineWall_oppositeUnipotent_mem_radical I e d p q hpq
      hd hpqval he f (-x) hx t
    obtain ⟨h₂, h₂₀⟩ := realSplitTwoLineWall_oppositeUnipotent_mem_radical I e d p q hpq
      hd hpqval he f y hy t
    obtain ⟨b, h⟩ := (hgeom _).mp ⟨h₁, h₂, h₁₀, h₂₀⟩
    have hv := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ M (u 1) (u 0)) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      symplecticMatrixRootVector_apply, smul_eq_mul, mul_one, zero_add] at hv
    have hsigned := realSplitTwoLineWallRoot_signed_entry I e d p q hpq hd hpqval he f
      (twoLineOppositeUnipotent t) 1 0
    change (Φ (twoLineOppositeUnipotent t)).val (u 1) (u 0) = α * t at hsigned
    change (Φ (twoLineOppositeUnipotent t)).val = 1 + b • R at h
    rwa [hv.symm.trans hsigned] at h
  refine ⟨y, a, htie, hmono, hLevi, hmatrix, fun g ↦ ?_⟩
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := (hgeom g).mp hg
    refine ⟨α * t, Subtype.ext ?_⟩
    rw [hmatrix, ← mul_assoc, hα, one_mul, ← ht]
  · rintro ⟨t, rfl⟩
    exact (hgeom _).mpr ⟨α * t, hmatrix t⟩

/-- For the actual two-line wall, the normalized ambient section obtained
by evaluation at the Levi identity has the same opposite-unipotent
integral as the local section on the merged Levi. -/
theorem realSplitTwoLineWall_normalizedStageIntegral
    {z : Fin n → ℝ} (Y : SplitFlagSmoothScheme z)
    (htie : swt z (u 1) = swt z (u 0))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {Iz : Type} [Fintype Iz] (b : Iz → ℝ) (ν₂ : Iz → ℂ)
    (D : Subgroup ↥(Flag z ⊓ Flag (-z))) (η : Representation ℂ D V) :
    let χ := Y.halfModularCharacterReal * splitFlagParameterCharacter z b ν₂
    let r := splitFlagLeviRetraction z
    let ι := realSplitTwoLineWallMergedLeviRoot I e d p q hpq hd hpqval he f z
      (by simpa only [realSplitTwoLineWallSignedAxis_grade] using htie)
    ∀ (F : coindV (Flag z).subtype (scalarCharacterTwist χ ((coind D.subtype η).comp r)))
      (v : Matrix.symplecticGroup (Fin n) ℝ → V) (_ : ∀ g, v g = (F.val g).val 1) g,
      (∫ t : ℝ, (F.val g).val (ι (twoLineOppositeUnipotent t * sl2Rotation (Real.pi / 2)))) =
        ∫ t : ℝ, v (Φ (twoLineOppositeUnipotent t * sl2Rotation (Real.pi / 2)) * g) := by
  intro χ r ι F v hv g
  let j : ↥(Flag z ⊓ Flag (-z)) →* Flag z := Subgroup.inclusion inf_le_left
  have hj : Function.LeftInverse r j := splitFlagLeviRetraction_retraction z
  exact normalizedInflated_integral_eq r j hj (Flag z).subtype D η χ volume
    (fun t ↦ ι (twoLineOppositeUnipotent t * sl2Rotation (Real.pi / 2)))
    (twoLine_character_oppositeUnipotent_rotation (χ.comp (j.comp ι))) F v hv g

section CompactMultiplicity

open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj

/-- For the original wall between two lines, the normalized opposite
unipotent integral is injective on an ambient compact multiplicity
whenever the corresponding local multiplicity operator is injective. -/
theorem realSplitTwoLineWall_stageMultiplicity_injective
    {x x' z : Fin n → ℝ} (Y : SplitFlagSmoothScheme z) (X' : SplitFlagSmoothScheme x')
    (hle : Flag x' ≤ Flag z)
    (htie : swt z (u 1) = swt z (u 0))
    {V V' U W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {Iz : Type} [Fintype Iz] (b : Iz → ℝ) (ν₂ : Iz → ℂ) :
    let Li := Flag z ⊓ Flag (-z)
    let D := (Flag x).comap Li.subtype
    let D' := (Flag x').comap Li.subtype
    let k := (symplecticMatrixPointEquiv ℝ ℝ n).toMonoidHom.comp
      (realGroupHom (originalSymplecticCompactInclusion n))
    let K := k.range
    let KL := K.comap Li.subtype
    let i := Li.subtype.subgroupComap K
    let χ := Y.halfModularCharacterReal * splitFlagParameterCharacter z b ν₂
    let r := splitFlagLeviRetraction z
    let rootEmbedding := realSplitTwoLineWallMergedLeviRoot I e d p q hpq hd hpqval he f z
      (by simpa only [realSplitTwoLineWallSignedAxis_grade] using htie)
    let v := fun t : ℝ ↦ twoLineOppositeUnipotent t * sl2Rotation (Real.pi / 2)
    ∀ (δ : Representation ℂ D V) (δ' : Representation ℂ D' V')
      (M : Subrepresentation ((coind D.subtype δ).comp KL.subtype))
      (A : M.toRepresentation.IntertwiningMap ((coind D'.subtype δ').comp KL.subtype))
      (τ : Representation ℂ K U) (σ : Representation ℂ K W) (σ' : Representation ℂ K W')
      (E : σ.IntertwiningMap
        ((coind (Flag z).subtype (scalarCharacterTwist χ ((coind D.subtype δ).comp r))).comp K.subtype)),
      Function.Injective E →
      Function.Injective (fun F : IntertwiningMap (τ.comp i) M.toRepresentation ↦ A.comp F) →
      ∀ (T : σ.IntertwiningMap σ') (ev : W' → V') (c : V →ₗ[ℂ] V')
        (_ : ∀ (F : τ.IntertwiningMap σ) w, (E (F w)).val 1 ∈ M),
        (∀ h : M.toSubmodule, (A h).val 1 = c (∫ t : ℝ, h.val.val (rootEmbedding (v t)))) →
        (∀ w : W, ev (T w) = c (∫ t : ℝ, ((E w).val (Φ (v t))).val 1)) →
        Function.Injective (fun F : τ.IntertwiningMap σ ↦ T.comp F) := by
  intro Li D D' k K KL i χ r rootEmbedding v δ δ' M A τ σ σ' E hE hA T ev c hM hlocal hambient
  let j : Li →* Flag z := Subgroup.inclusion inf_le_left
  have hr : Function.LeftInverse r j := splitFlagLeviRetraction_retraction z
  have hχ (a : KL) : χ (j (KL.subtype a)) = 1 := by
    apply Y.matrixNormalization_eq_one_of_orthogonal
    have hmem : a.val.val ∈ k.range := a.property
    obtain ⟨q₀, hq₀⟩ := hmem
    change a.val.val.val.transpose * a.val.val.val = 1
    rw [← hq₀]
    exact originalSymplecticCompactInclusion_orthogonal n q₀
  exact normalizedStageMultiplicity_injective r j hr (Flag z).subtype
    K.subtype KL.subtype i (fun _ ↦ rfl) D D' δ δ' χ hχ volume
    (fun t ↦ rootEmbedding (v t))
    (twoLine_character_oppositeUnipotent_rotation (χ.comp (j.comp rootEmbedding))) M A
    (X'.exists_refinedLeviCompact_factor hle) Y.exists_matrixParabolicCompact_factor
    τ σ σ' E hE hA T ev c hM hlocal hambient

end CompactMultiplicity

end OriginalWall

section RelativeCoefficient

variable {n : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Flag" => symplecticSplitFlagParabolic

/-- The inducing coefficient on the Levi intersection is obtained by
restricting the refined coefficient and dividing by the coarser
normalizing character. -/
def SplitFlagSmoothScheme.relativeNormalizedCoefficient
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ) :
    Representation ℂ ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype) V :=
  let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
  let jx := ((Flag y ⊓ Flag (-y)).subtype.comp D.subtype).codRestrict (Flag x) (fun d ↦ d.property)
  let jy := (Subgroup.inclusion (show Flag y ⊓ Flag (-y) ≤ Flag y from inf_le_left)).comp D.subtype
  let χx := X.halfModularCharacterReal * splitFlagParameterCharacter x a ν
  let χy := Y.halfModularCharacterReal * splitFlagParameterCharacter y b ν₂
  scalarCharacterTwist ((χx.comp jx) * (χy.comp jy)⁻¹)
    (δ.comp ((splitFlagLeviRetraction x).comp jx))

/-- Dividing the original normalized inducing coefficient by the coarser
normalizing action leaves the intrinsic half-modular character of the
relative parabolic and the ratio of the two exponent characters. -/
theorem SplitFlagSmoothScheme.relativeNormalizedCoefficient_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ)
    (d : ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype)) :
    let px : Flag x := ⟨d.val.val, d.property⟩
    let py : Flag y := ⟨d.val.val, d.val.property.1⟩
    X.relativeNormalizedCoefficient Y δ a ν b ν₂ d =
      ((Y.relativeHalfModularCharacter x d * splitFlagParameterCharacter x a ν px *
        (splitFlagParameterCharacter y b ν₂ py)⁻¹ : ℂˣ) : ℂ) •
          δ (splitFlagLeviRetraction x px) := by
  intro px py
  change (((X.halfModularCharacterReal px * splitFlagParameterCharacter x a ν px) *
      (Y.halfModularCharacterReal py * splitFlagParameterCharacter y b ν₂ py)⁻¹ : ℂˣ) : ℂ) •
        δ (splitFlagLeviRetraction x px) = _
  rw [X.halfModularCharacterReal_refinement_intrinsic Y hmono d]
  apply congrArg (fun z : ℂˣ ↦ (z : ℂ) • δ (splitFlagLeviRetraction x px))
  calc
    _ = (Y.relativeHalfModularCharacter x d * splitFlagParameterCharacter x a ν px *
        (splitFlagParameterCharacter y b ν₂ py)⁻¹) *
        (Y.halfModularCharacterReal py * (Y.halfModularCharacterReal py)⁻¹) := by
      rw [_root_.mul_inv_rev]
      ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]

/-- The normalized inducing action relative to the coarser parabolic
descends to its Levi intersection. The relative character is the finer
normalizing character divided by the restriction of the coarser one. -/
theorem SplitFlagSmoothScheme.relativeNormalizedCoefficient_inflates
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ) :
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let B := D.comap r
    let rD := (r.comp B.subtype).codRestrict D (fun p ↦ p.property)
    let i : B →* Flag x := ((Flag y).subtype.comp B.subtype).codRestrict (Flag x)
      (fun p ↦ (splitFlag_refined_eq_comap_leviRetraction x y hmono).ge p.property)
    let χx := X.halfModularCharacterReal * splitFlagParameterCharacter x a ν
    let χy := Y.halfModularCharacterReal * splitFlagParameterCharacter y b ν₂
    scalarCharacterTwist ((χx.comp i) * (χy.comp B.subtype)⁻¹)
      (δ.comp ((splitFlagLeviRetraction x).comp i)) =
        (X.relativeNormalizedCoefficient Y δ a ν b ν₂).comp rD := by
  intro D r B rD i χx χy
  have hx (g : Flag x) (hg : splitFlagLeviRetraction x g = 1) : χx g = 1 :=
    X.matrixNormalization_eq_one_on_radical a ν g hg
  have hy (g : Flag y) (hg : splitFlagLeviRetraction y g = 1) : χy g = 1 :=
    Y.matrixNormalization_eq_one_on_radical b ν₂ g hg
  exact splitFlag_relativeCoefficient_eq_inflation x y hmono δ χx χy hx hy

/-- The normalized inducing action relative to the coarser parabolic
descends to its Levi intersection. The relative character is the finer
normalizing character divided by the restriction of the coarser one. -/
theorem SplitFlagSmoothScheme.relativeNormalizedCoefficient_descends
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ) :
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let B := D.comap r
    let rD := (r.comp B.subtype).codRestrict D (fun p ↦ p.property)
    let i : B →* Flag x := ((Flag y).subtype.comp B.subtype).codRestrict (Flag x)
      (fun p ↦ (splitFlag_refined_eq_comap_leviRetraction x y hmono).ge p.property)
    let χx := X.halfModularCharacterReal * splitFlagParameterCharacter x a ν
    let χy := Y.halfModularCharacterReal * splitFlagParameterCharacter y b ν₂
    ∃ δD : Representation ℂ D V,
      scalarCharacterTwist ((χx.comp i) * (χy.comp B.subtype)⁻¹)
        (δ.comp ((splitFlagLeviRetraction x).comp i)) = δD.comp rD := by
  intro D r B rD i χx χy
  exact ⟨X.relativeNormalizedCoefficient Y δ a ν b ν₂,
    X.relativeNormalizedCoefficient_inflates Y hmono δ a ν b ν₂⟩

set_option maxHeartbeats 2200000 in
/-- Normalized induction from a refined real split flag equals normalized
induction through the coarser split Levi. The equivalence evaluates each
Levi section at the identity, and the intermediate character accounts for
evaluation at any other Levi point. -/
theorem SplitFlagSmoothScheme.normalizedInduction_via_coarserLevi
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ) :
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let χx := X.halfModularCharacterReal * splitFlagParameterCharacter x a ν
    let χy := Y.halfModularCharacterReal * splitFlagParameterCharacter y b ν₂
    let σ := scalarCharacterTwist χx (δ.comp (splitFlagLeviRetraction x))
    let η := X.relativeNormalizedCoefficient Y δ a ν b ν₂
    let ρ := scalarCharacterTwist χy ((coind D.subtype η).comp r)
    ∃ E : Representation.Equiv (coind (Flag y).subtype ρ) (coind (Flag x).subtype σ),
      (∀ F g, (E F).val g = (F.val g).val 1) ∧
      ∀ F (p : Flag y) g, (E F).val (p.val * g) = (χy p : ℂ) • (F.val g).val (r p) := by
  intro D r χx χy σ η ρ
  let B := D.comap r
  let rD := r.subgroupComap D
  let i : B →* Flag x := ((Flag y).subtype.comp B.subtype).codRestrict (Flag x)
    (fun p ↦ (splitFlag_refined_eq_comap_leviRetraction x y hmono).ge p.property)
  have hle : Flag x ≤ Flag y := by
    intro g hg u v huv
    exact hg (neg_lt_neg (hmono u v (neg_lt_neg_iff.mp huv)))
  have hi : Function.Surjective i := by
    intro p
    let bp : Flag y := ⟨p.val, hle p.property⟩
    have hbp : bp ∈ B := (splitFlag_refined_eq_comap_leviRetraction x y hmono).le p.property
    exact ⟨⟨bp, hbp⟩, Subtype.ext rfl⟩
  have hη := X.relativeNormalizedCoefficient_inflates Y hmono δ a ν b ν₂
  change scalarCharacterTwist ((χx.comp i) * (χy.comp B.subtype)⁻¹)
    (δ.comp ((splitFlagLeviRetraction x).comp i)) = η.comp rD at hη
  let τ := scalarCharacterTwist (χy.comp B.subtype) (η.comp rD)
  have hτ : τ = σ.comp i := by
    change scalarCharacterTwist (χy.comp B.subtype) (η.comp rD) = σ.comp i
    rw [← hη]
    apply MonoidHom.ext
    intro p
    apply LinearMap.ext
    intro v
    change (χy p.val : ℂ) • ((↑(χx (i p) * (χy p.val)⁻¹) : ℂ) •
      δ (splitFlagLeviRetraction x (i p)) v) =
      (χx (i p) : ℂ) • δ (splitFlagLeviRetraction x (i p)) v
    have h : χy p.val * (χx (i p) * (χy p.val)⁻¹) = χx (i p) := by
      rw [← mul_assoc, mul_comm (χy p.val), mul_assoc, mul_inv_cancel, mul_one]
    rw [smul_smul, ← Units.val_mul, h]
  let Q := coindV ((Flag y).subtype.comp B.subtype) τ
  let T := coindV (Flag x).subtype σ
  let e : Q ≃ₗ[ℂ] T :=
    { toFun := fun f ↦ ⟨f.val, by
        intro p g
        obtain ⟨c, rfl⟩ := hi p
        have h := f.property c g
        change f.val ((i c).val * g) = τ c (f.val g) at h
        change f.val ((i c).val * g) = σ (i c) (f.val g)
        simpa only [hτ, MonoidHom.comp_apply] using h⟩
      invFun := fun f ↦ ⟨f.val, by
        intro c g
        change f.val ((i c).val * g) = τ c (f.val g)
        rw [hτ]
        exact f.property (i c) g⟩
      left_inv := fun f ↦ Subtype.ext rfl
      right_inv := fun f ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E₀ : (coind ((Flag y).subtype.comp B.subtype) τ).Equiv (coind (Flag x).subtype σ) :=
    Representation.Equiv.mk e (fun g ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl)
  let j : ↥(Flag y ⊓ Flag (-y)) →* Flag y := Subgroup.inclusion inf_le_left
  have hr : Function.Surjective r := fun l ↦ ⟨j l, splitFlagLeviRetraction_retraction y l⟩
  obtain ⟨E, hE₁, hE₂⟩ := exists_equiv_normalizedCoinduced_via_levi r hr (Flag y).subtype D χy η
  let E₁ : (coind (Flag y).subtype ρ).Equiv (coind ((Flag y).subtype.comp B.subtype) τ) := E
  let E₂ : (coind (Flag y).subtype ρ).Equiv (coind (Flag x).subtype σ) := E₁.trans E₀
  refine ⟨E₂, ?_, ?_⟩
  · intro (F : coindV (Flag y).subtype ρ) g
    change (E F).val g = _
    exact hE₁ F g
  · intro (F : coindV (Flag y).subtype ρ) p g
    change (E F).val ((Flag y).subtype p * g) = _
    exact hE₂ F p g

set_option maxHeartbeats 2200000 in
/-- Normalized induction from a refined real split flag equals normalized
induction through the coarser split Levi. The equivalence evaluates each
Levi section at the identity, and the intermediate character accounts for
evaluation at any other Levi point. -/
theorem SplitFlagSmoothScheme.exists_equiv_normalizedInduction_via_coarserLevi
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℝ) (ν : I → ℂ) (b : J → ℝ) (ν₂ : J → ℂ) :
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let χx := X.halfModularCharacterReal * splitFlagParameterCharacter x a ν
    let χy := Y.halfModularCharacterReal * splitFlagParameterCharacter y b ν₂
    let σ := scalarCharacterTwist χx (δ.comp (splitFlagLeviRetraction x))
    ∃ η : Representation ℂ D V,
      let ρ := scalarCharacterTwist χy ((coind D.subtype η).comp r)
      ∃ E : Representation.Equiv (coind (Flag y).subtype ρ) (coind (Flag x).subtype σ),
        (∀ F g, (E F).val g = (F.val g).val 1) ∧
        ∀ F (p : Flag y) g, (E F).val (p.val * g) = (χy p : ℂ) • (F.val g).val (r p) := by
  intro D r χx χy σ
  exact ⟨X.relativeNormalizedCoefficient Y δ a ν b ν₂,
    X.normalizedInduction_via_coarserLevi Y hmono δ a ν b ν₂⟩

end RelativeCoefficient

end ClassicalFPP.SectionFour
