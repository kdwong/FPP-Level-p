import ClassicalFPP.SectionFourTwoLineWallCoefficient
import ClassicalFPP.SectionFourTwoLineWallHaar
import ClassicalFPP.SectionFourTwoLineWallRadical
import ClassicalFPP.SectionFourTwoLineBruhatCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-! Evaluation of the two-line integral in the original symplectic compact picture. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Scheme
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

private local instance wallIntegralFactorGroup (Q : Grp (Over Base)) : GrpObj (Q.X.left.asOver Base) :=
  Q.grp

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q)

local notation "S" => lemma47SplitAxis I e d
local notation "ε" => (fun i ↦ decide (S i < 0))
local notation "KC" => symplecticOrthogonalSubgroup (Fin n)
local notation "Φ" => realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f

/-- The two-line rotation in the actual maximal compact subgroup. -/
def realSplitTwoLineWallCompactRotation (t : ℝ) : KC :=
  ⟨Φ (sl2Rotation t), realSplitTwoLineWallRoot_rotation_orthogonal I e d p q hpq hd hpqval he f t⟩

/-- Evaluation of the two-line opposite-unipotent integral on a
multiplicity map for the original symplectic group. The two-line circle
is the embedded compact circle of the signed wall. The hypotheses on the
inducing action are triviality on the active diagonal before twisting
and the specified differential of the twist. The Levi retraction kills
its upper unipotent subgroup. -/
theorem realSplitTwoLineWall_oppositeUnipotent_integral
    (x : Fin n → ℝ)
    (horder : let y (i : Fin n) := if ε i then -x i else x i
      y (realSplitTwoLineWallAxes I e p q hpq f 1) <
        y (realSplitTwoLineWallAxes I e p q hpq f 0))
    {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (χ : symplecticSplitFlagParabolic x →* ℂˣ)
    (δ : Representation ℂ
      ↥(symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x)) V)
    (τ : Representation ℂ KC U) (s : ℝ) :
    let B := realSplitTwoLineWallBorel I e d p q hpq hd hpqval he f x horder.le
    let ρ := δ.comp (splitFlagLeviRetraction x)
    let σ := scalarCharacterTwist χ ρ
    ∀ (_hDiagonal : ∀ t : ℝ, ρ (B (twoLineBorelDiagonal t)) = 1)
      (_hχ : HasDerivAt (fun t : ℝ ↦ (χ (B (twoLineBorelDiagonal t)) : ℂ))
        ((s + 1 : ℝ) : ℂ) 0)
      (F : τ.IntertwiningMap ((Representation.coind (symplecticSplitFlagParabolic x).subtype σ).comp
        (KC).subtype)) (v : U),
      (∫ a : ℝ, (F v).val (Φ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          (F (τ (realSplitTwoLineWallCompactRotation I e d p q hpq hd hpqval he f t) v)).val 1 := by
  intro B ρ σ hDiagonal hχ F v
  have hUnipotent (u : ℝ) : ρ (B (twoLineBorelUnipotent u)) = 1 := by
    change δ (splitFlagLeviRetraction x (B (twoLineBorelUnipotent u))) = 1
    rw [realSplitTwoLineWallBorel_upperUnipotent_leviRetraction I e d p q hpq hd hpqval he
      f x horder u, map_one]
  refine twoLine_oppositeUnipotent_integral_on_frobenius
    (symplecticSplitFlagParabolic x).subtype (KC).subtype Φ σ τ
    (realSplitTwoLineWallCompactRotation I e d p q hpq hd hpqval he f) (fun _ ↦ rfl)
    s (fun t ht ↦ B (twoLineBruhatSpecialLinearBorel t ht)) (fun _ _ ↦ rfl) ?_ F v
  intro t ht w
  have hδ : ρ (B (twoLineBruhatSpecialLinearBorel t ht)) = 1 := by
    rw [twoLineBruhatSpecialLinearBorel_factorization t ht, map_mul, map_mul, hDiagonal,
      hUnipotent, mul_one]
  have hs := twoLineBruhat_character_eq_rpow (χ.comp B) (s + 1) hχ t ht
  change (χ (B (twoLineBruhatSpecialLinearBorel t ht)) : ℂ) = _ at hs
  change (χ (B (twoLineBruhatSpecialLinearBorel t ht)) : ℂ) •
    ρ (B (twoLineBruhatSpecialLinearBorel t ht)) w = _
  rw [hs, hδ, Module.End.one_apply]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm


local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "u" => realSplitTwoLineWallSignedAxis I e d p q hpq f
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- On adjacent positive singleton grades, the opposite-unipotent integral
in the actual normalized compact picture has the two-line sine density.
Only the untwisted action on the positive coroot enters the formula. -/
theorem realSplitTwoLineWall_normalized_oppositeUnipotent_integral
    (x : Fin n → ℝ) (T : SplitFlagSmoothScheme x)
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0)
    {L : Type} [Fintype L] (a : L → ℝ) (ν : L → ℝ)
    (i₀ i₁ : L) (ha : Function.Injective a) (ha₀ : ∀ j, 0 < a j)
    (h₀ : a i₀ = w x (u 0)) (h₁ : a i₁ = w x (u 1))
    {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (δ : Representation ℂ
      ↥(symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x)) V)
    (τ : Representation ℂ KC U) :
    let χ := T.halfModularCharacterReal * splitFlagParameterCharacter x a (fun j ↦ (ν j : ℂ))
    let σ := scalarCharacterTwist χ (δ.comp (splitFlagLeviRetraction x))
    let s := ν i₀ - ν i₁
    ∀ (_hDiagonal : ∀ t : ℝ, δ (realSplitTwoLineWallLeviDiagonal I e d p q hpq
          hd hpqval he f x t) = 1)
      (F : τ.IntertwiningMap ((Representation.coind (symplecticSplitFlagParabolic x).subtype σ).comp
        (KC).subtype)) (v : U),
      (∫ b : ℝ, (F v).val (Φ (twoLineOppositeUnipotent b * sl2Rotation (Real.pi / 2)))) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          (F (τ (realSplitTwoLineWallCompactRotation I e d p q hpq hd hpqval he f t) v)).val 1 := by
  intro χ σ s hDiagonal F v
  have horder : (if ε (ax 1) then -x (ax 1) else x (ax 1)) <
      (if ε (ax 0) then -x (ax 0) else x (ax 0)) := by simpa only [realSplitTwoLineWallSignedAxis_grade] using hqp
  let B := realSplitTwoLineWallBorel I e d p q hpq hd hpqval he f x horder.le
  have hB (t : ℝ) : B (twoLineBorelDiagonal t) =
      realSplitTwoLineWallDiagonalCurve I e d p q hpq hd hpqval he f x t :=
    realSplitTwoLineWallBorel_diagonal_eq_curve I e d p q hpq hd hpqval he f x horder.le t
  have hχ := realSplitTwoLineWall_normalizingCharacter_hasDerivAt
    I e d p q hpq f x hd hpqval he T hq hqp hadj a ν i₀ i₁ ha ha₀ h₀ h₁
  refine realSplitTwoLineWall_oppositeUnipotent_integral I e d p q hpq hd hpqval he f
    x horder χ δ τ s ?_ ?_ F v
  · intro t
    change δ (splitFlagLeviRetraction x (B (twoLineBorelDiagonal t))) = 1
    rw [hB, realSplitTwoLineWallDiagonalCurve_retraction]
    exact hDiagonal t
  · change HasDerivAt (fun t : ℝ ↦ (χ (B (twoLineBorelDiagonal t)) : ℂ)) _ _
    simpa only [hB] using hχ


/-- In the standard tensor of residual, plane and parity factors the
positive coroot acts trivially before normalization. Hence the actual
opposite-unipotent integral has the two-line compact density on the
entire detecting multiplicity space. -/
theorem realSplitTwoLineWall_normalized_integral_of_untwistedFactors
    (x : Fin n → ℝ) (T : SplitFlagSmoothScheme x)
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0)
    {D : Type} [Fintype D] (a : D → ℝ) (ν : D → ℝ)
    (i₀ i₁ : D) (ha : Function.Injective a) (ha₀ : ∀ j, 0 < a j)
    (h₀ : a i₀ = w x (u 0)) (h₁ : a i₁ = w x (u 1))
    {G₀ : Type*} {C : Type} [Group G₀] [Fintype C] [DecidableEq C]
    (r : (pt ⟶ ((T.parabolic : Grp (Over Base)).X)) →* G₀)
    (r₀ : G₀ →* Matrix.GeneralLinearGroup C ℝ)
    (hr₀ : Function.Injective r₀) (b₀ : C ≃ lemma47SplitFibre x 0)
    (hr : r₀.comp r = T.fibreRealProjection b₀)
    {K L : Type*} {A : K → Type} {B : L → Type}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Nontrivial (A k)]
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    (aP : K → ℝ) (bP : ∀ k, A k ≃ lemma47SplitFibre x (aP k))
    (aL : L → ℝ) (bL : ∀ l, B l ≃ lemma47SplitFibre x (aL l)) (parity : L → ℕ)
    (haP : ∀ k, 0 ≤ aP k)
    {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (δ : Representation ℂ (G₀ × (∀ k, Matrix.GeneralLinearGroup (A k) ℝ) × (L → ℂˣ)) V)
    (τ : Representation ℂ KC U) :
    let j := (Subgroup.inclusion (show
      symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) ≤
        symplecticSplitFlagParabolic x from inf_le_left))
    let δ' := δ.comp ((T.untwistedFactorProjection r aP bP aL bL parity).comp
      (T.parabolicRealEquiv.symm.toMonoidHom.comp j))
    let χ := T.halfModularCharacterReal * splitFlagParameterCharacter x a (fun j ↦ (ν j : ℂ))
    let σ := scalarCharacterTwist χ (δ'.comp (splitFlagLeviRetraction x))
    let s := ν i₀ - ν i₁
    ∀ (F : τ.IntertwiningMap ((Representation.coind (symplecticSplitFlagParabolic x).subtype σ).comp
        (KC).subtype)) (v : U),
      (∫ b : ℝ, (F v).val (Φ (twoLineOppositeUnipotent b * sl2Rotation (Real.pi / 2)))) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          (F (τ (realSplitTwoLineWallCompactRotation I e d p q hpq hd hpqval he f t) v)).val 1 := by
  intro j δ' χ σ s F v
  have hactive (k : Fin 2) : 0 < w x (u k) := by
    fin_cases k
    · exact hq.trans hqp
    · exact hq

  have hother (k : K) (j : Fin 2) : aP k ≠ w x (u j) := by
    intro hj
    have hsingle (i : A k) : (bP k i).val = u j := by
      have hi : w x (bP k i).val = w x (u j) := (bP k i).property.trans hj
      have hb : w x (u 1) ≤ w x (bP k i).val ∧ w x (bP k i).val ≤ w x (u 0) := by
        rw [hi]
        fin_cases j
        · exact ⟨hqp.le, le_rfl⟩
        · exact ⟨le_rfl, hqp.le⟩
      rcases hadj _ hb.1 hb.2 with h | h
      · rw [h] at hi
        fin_cases j
        · exact ((ne_of_lt hqp) hi).elim
        · exact h
      · rw [h] at hi
        fin_cases j
        · exact h
        · exact ((ne_of_gt hqp) hi).elim
    obtain ⟨v, v', hv⟩ := exists_pair_ne (A k)
    exact hv ((bP k).injective (Subtype.ext ((hsingle v).trans (hsingle v').symm)))
  refine realSplitTwoLineWall_normalized_oppositeUnipotent_integral I e d p q hpq hd hpqval he f
    x T hq hqp hadj a ν i₀ i₁ ha ha₀ h₀ h₁ δ' τ ?_ F v
  intro t
  change δ (T.untwistedFactorProjection r aP bP aL bL parity
    (T.parabolicRealEquiv.symm (realSplitTwoLineWallDiagonalCurve I e d p q hpq hd hpqval he f x t))) = 1
  rw [realSplitTwoLineWall_untwistedFactorProjection_eq_one I e d p q hpq hd hpqval he f x
    T r r₀ hr₀ b₀ hr aP bP aL bL parity hactive haP hother t, map_one]

end ClassicalFPP.SectionFour
