import ClassicalFPP.SectionFiveExchangeCasimirTrace
import ClassicalFPP.SectionFiveExchangePrefixBound
import Mathlib.Tactic.Module

/-! The reverse exchange for the two additional compact rows in Proposition 5.3. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct Matrix BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "A" => exchangeE 0
local notation "B" => exchangeE 1
local notation "F" => exchangeF 0
local notation "G" => exchangeF 1
local notation "R" => exchangeF 3
local notation "P" => exchangeNoncompact (Fin 2)

namespace ReverseExchange

attribute [local simp] Sum.inl_ne_inr Sum.inr_ne_inl

private theorem rootWeights (a b : ℂ) :
    ⁅exchangeH a b, A⁆ = (a - b) • A ∧ ⁅exchangeH a b, B⁆ = (2 * b) • B ∧
    ⁅exchangeH a b, F⁆ = (b - a) • F ∧ ⁅exchangeH a b, G⁆ = (-2 * b) • G ∧
    ⁅exchangeH a b, R⁆ = (-2 * a) • R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp only [LieSubalgebra.coe_bracket, exchangeH, exchangeCartan, Ring.lie_def] <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    norm_num [exchangeE, exchangeF, exchangePositiveRoot, Matrix.single, Matrix.smul_apply,
      smul_eq_mul] <;> ring

private theorem rootBrackets :
    ⁅A, G⁆ = 0 ∧ ⁅B, F⁆ = 0 ∧ ⁅B, R⁆ = 0 ∧ ⁅A, R⁆ = -⁅G, F⁆ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exchangeE, exchangeF, exchangePositiveRoot, Ring.lie_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single]

private theorem tripleB : IsSl2Triple (exchangeH 0 1) B G := by
  refine ⟨?_, exchange_root_bracket 1, ?_, ?_⟩
  · intro h
    have he := congrArg (fun X : exchangeLie ↦ X.val (.inl 0) (.inl 0)) h
    norm_num [exchangeH, exchangeCartan, Matrix.diagonal] at he
  · rw [(rootWeights 0 1).2.1, mul_one, two_smul, two_smul]
  · rw [(rootWeights 0 1).2.2.2.1, mul_one, neg_smul, two_smul, two_smul]

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]

private def Row (u : T) (r s : ℂ) : Prop :=
  ∀ a b : ℂ, ⁅exchangeH a b, u⁆ = (r * a + s * b) • u

private theorem rowA {u : T} {r s : ℂ} (h : Row u r s) : Row ⁅A, u⁆ (r + 1) (s - 1) := by
  intro a b
  rw [leibniz_lie, (rootWeights a b).1, smul_lie, h a b, lie_smul]
  module

private theorem rowB {u : T} {r s : ℂ} (h : Row u r s) : Row ⁅B, u⁆ r (s + 2) := by
  intro a b
  rw [leibniz_lie, (rootWeights a b).2.1, smul_lie, h a b, lie_smul]
  module

private theorem rowF {u : T} {r s : ℂ} (h : Row u r s) : Row ⁅F, u⁆ (r - 1) (s + 1) := by
  intro a b
  rw [leibniz_lie, (rootWeights a b).2.2.1, smul_lie, h a b, lie_smul]
  module

private theorem rowG {u : T} {r s : ℂ} (h : Row u r s) : Row ⁅G, u⁆ r (s - 2) := by
  intro a b
  rw [leibniz_lie, (rootWeights a b).2.2.2.1, smul_lie, h a b, lie_smul]
  module

private theorem rowR {u : T} {r s : ℂ} (h : Row u r s) : Row ⁅R, u⁆ (r - 2) s := by
  intro a b
  rw [leibniz_lie, (rootWeights a b).2.2.2.2, smul_lie, h a b, lie_smul]
  module

private theorem actAF {u : T} {r s : ℂ} (h : Row u r s) :
    ⁅A, ⁅F, u⁆⁆ = (r - s) • u + ⁅F, ⁅A, u⁆⁆ := by
  rw [leibniz_lie, exchange_root_bracket]
  change ⁅exchangeH 1 (-1), u⁆ + _ = _
  rw [h 1 (-1)]
  module

private theorem actBG {u : T} {r s : ℂ} (h : Row u r s) :
    ⁅B, ⁅G, u⁆⁆ = s • u + ⁅G, ⁅B, u⁆⁆ := by
  rw [leibniz_lie, exchange_root_bracket]
  change ⁅exchangeH 0 1, u⁆ + _ = _
  rw [h 0 1, mul_zero, mul_one, zero_add]

private theorem actAG (u : T) : ⁅A, ⁅G, u⁆⁆ = ⁅G, ⁅A, u⁆⁆ := by
  rw [leibniz_lie, rootBrackets.1, zero_lie, zero_add]

private theorem actBF (u : T) : ⁅B, ⁅F, u⁆⁆ = ⁅F, ⁅B, u⁆⁆ := by
  rw [leibniz_lie, rootBrackets.2.1, zero_lie, zero_add]

private theorem lowerZero [Module.Finite ℂ T] {u : T} {r : ℂ}
    (h : Row u r 0) (he : ⁅B, u⁆ = 0) : ⁅G, u⁆ = 0 := by
  by_cases hu : u = 0
  · rw [hu, lie_zero]
  have hp : tripleB.HasPrimitiveVectorWith u (0 : ℂ) :=
    ⟨hu, by simpa using h 0 1, he⟩
  simpa only [zero_add, pow_one, LieModule.toEnd_apply_apply] using
    hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)

private theorem upperVanish [Module.Finite ℂ T] [Nontrivial T]
    [LieModule.IsIrreducible ℂ exchangeLie T]
    (l k : ℕ) (hk : k ≤ 1) (v : T) (hv : v ≠ 0)
    (hvH : Row v ((l + 1 : ℕ) : ℂ) ((1 - k : ℕ) : ℂ))
    (hvA : ⁅A, v⁆ = 0) (hvB : ⁅B, v⁆ = 0) (w : T) (hw : Row w l k) :
    ⁅A, ⁅A, w⁆⁆ = 0 ∧ ⁅A, ⁅B, ⁅A, w⁆⁆⁆ = 0 ∧ ⁅B, ⁅B, ⁅A, w⁆⁆⁆ = 0 ∧
      (k = 1 → ⁅B, ⁅A, w⁆⁆ = 0) := by
  let μ : Weight 2 := ![l + 1, 1 - k]
  have bound {u : T} {r s : ℂ} (hu : Row u r s) (hne : u ≠ 0) :
      r.re ≤ (l : ℝ) + 1 ∧ (r + s).re ≤ ((l : ℝ) + 1) + ((1 - k : ℕ) : ℝ) := by
    let d := LieModule.toEnd ℂ exchangeLie T
    have h₁ : d (exchangeH 1 0) u = r • u := by
      change ⁅exchangeH 1 0, u⁆ = _
      simpa using hu 1 0
    have h₂ : d (exchangeH 1 1) u = (r + s) • u := by
      change ⁅exchangeH 1 1, u⁆ = _
      simpa using hu 1 1
    have hp := exchangeHighest_isHighestWeightVector (μ 0 : ℂ) (μ 1 : ℂ) v hv hvH hvA hvB
    have hi := lieIrreducible_pullback_equiv (M := T) exchangePlaneSwapLieEquiv
    let ρ := d.comp exchangePlaneSwapLieEquiv.toLieHom
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T ρ
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T ρ
    letI : LieModule.IsIrreducible ℂ exchangeLie T := hi
    have hrow : ![(μ 0 : ℂ), (μ 1 : ℂ)] = (fun i : Fin 2 ↦ (μ i : ℂ)) := by
      funext i
      fin_cases i <;> rfl
    have hp' : IsHighestWeightVector (minusculeCartan (I := Fin 2)) (minusculePositiveAlgebra 1)
        (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v := by simpa only [hrow] using hp
    have hspec := minuscule_prefix_spectral_bounds (n := 1) μ v hp'
    constructor
    · have hh : LieModule.toEnd ℂ exchangeLie T (minusculePrefixElement 2 1).val u = r • u := by
        change d (exchangePlaneSwapLieEquiv (minusculePrefixElement 2 1).val) u = _
        rw [show exchangePlaneSwapLieEquiv (minusculePrefixElement 2 1).val = exchangeH 1 0 by
          simpa [minusculePrefixElement] using
            exchangePlaneSwapLieEquiv_diagonal (fun i : Fin 2 ↦ if i.val < 1 then 1 else 0)]
        exact h₁
      simpa [μ, Fin.sum_univ_two] using (hspec 1).2 r u hne hh
    · have hh : LieModule.toEnd ℂ exchangeLie T (minusculePrefixElement 2 2).val u = (r + s) • u := by
        change d (exchangePlaneSwapLieEquiv (minusculePrefixElement 2 2).val) u = _
        rw [show exchangePlaneSwapLieEquiv (minusculePrefixElement 2 2).val = exchangeH 1 1 by
          simpa [minusculePrefixElement] using
            exchangePlaneSwapLieEquiv_diagonal (fun i : Fin 2 ↦ if i.val < 2 then 1 else 0)]
        exact h₂
      simpa [μ, Fin.sum_univ_two] using (hspec 2).2 (r + s) u hne hh
  have hx := rowA hw
  have hy := rowB hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hn
    have h := (bound (rowA hx) hn).1
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at h
    linarith
  · by_contra hn
    have h := (bound (rowA hy) hn).1
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at h
    linarith
  · by_contra hn
    have h := (bound (rowB hy) hn).2
    have hle : ((1 - k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.sub_le 1 k
    norm_num at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro he
    by_contra hn
    have h := (bound hy hn).2
    norm_num [he] at h

private theorem zeroCoefficients [Module.Finite ℂ T] (l : ℕ) (w : T)
    (hw : Row w l 0) (hwB : ⁅B, w⁆ = 0)
    (hAx : ⁅A, ⁅A, w⁆⁆ = 0) (hAy : ⁅A, ⁅B, ⁅A, w⁆⁆⁆ = 0)
    (hBy : ⁅B, ⁅B, ⁅A, w⁆⁆⁆ = 0)
    (unique : ∀ z : T, Row z l 0 → ⁅A, z⁆ = 0 → ⁅B, z⁆ = 0 → z = 0) :
    ∃ t s : T, Row t (l - 1) (0 + 1) ∧ Row s (l - 1) (0 - 1) ∧
      ⁅A, t⁆ = (-2 : ℂ) • w ∧ ⁅B, t⁆ = 0 ∧ ⁅A, s⁆ = 0 ∧ ⁅B, s⁆ = -t := by
  let x := ⁅A, w⁆
  let y := ⁅B, x⁆
  change ⁅A, x⁆ = 0 at hAx
  change ⁅A, y⁆ = 0 at hAy
  change ⁅B, y⁆ = 0 at hBy
  have hx : Row x (l + 1) (-1) := by simpa using rowA hw
  have hy : Row y (l + 1) 1 := by convert rowB hx using 1 <;> ring
  have hGw := lowerZero hw hwB
  have hGx : ⁅G, x⁆ = 0 := by rw [show x = ⁅A, w⁆ from rfl, ← actAG, hGw, lie_zero]
  have hGy : ⁅G, y⁆ = x := by
    have h := actBG hx
    rw [hGx, lie_zero, neg_one_smul] at h
    change (0 : T) = -x + ⁅G, y⁆ at h
    exact (show ⁅G, y⁆ = x + (-x + ⁅G, y⁆) by abel).trans
      (by rw [← h, add_zero])
  have hFx : Row ⁅F, x⁆ l 0 := by simpa using rowF hx
  have hFy : Row ⁅F, y⁆ l 2 := by convert rowF hy using 1 <;> ring
  have hGFy : Row ⁅G, ⁅F, y⁆⁆ l 0 := by simpa using rowG hFy
  have hAFx : ⁅A, ⁅F, x⁆⁆ = ((l : ℂ) + 2) • x := by
    rw [actAF hx, hAx, lie_zero]
    module
  have hAFy : ⁅A, ⁅F, y⁆⁆ = (l : ℂ) • y := by
    rw [actAF hy, hAy, lie_zero]
    module
  have hBGFy : ⁅B, ⁅G, ⁅F, y⁆⁆⁆ = (2 : ℂ) • ⁅F, y⁆ := by
    rw [actBG hFy, actBF, hBy, lie_zero, lie_zero, add_zero]
  have hrel : (2 : ℂ) • ⁅F, x⁆ - ⁅G, ⁅F, y⁆⁆ = ((l : ℂ) + 4) • w := by
    apply sub_eq_zero.mp
    apply unique
    · intro a b
      rw [lie_sub, lie_sub, lie_smul, hFx a b, hGFy a b, lie_smul, hw a b]
      module
    · rw [lie_sub, lie_sub, lie_smul, hAFx, actAG, hAFy, lie_smul, hGy, lie_smul]
      change _ - ((l : ℂ) + 4) • x = 0
      module
    · rw [lie_sub, lie_sub, lie_smul, actBF, hBGFy, lie_smul, hwB, smul_zero]
      change (2 : ℂ) • ⁅F, y⁆ - (2 : ℂ) • ⁅F, y⁆ - 0 = 0
      abel
  let d := 2 * ((l : ℂ) + 2)
  have hd : d ≠ 0 := by
    have hl : 0 < (l : ℝ) + 2 := by positivity
    exact mul_ne_zero (by norm_num) (by simpa using Complex.ofReal_ne_zero.mpr hl.ne')
  let t := d⁻¹ • ((-2 * ((l : ℂ) + 5)) • ⁅F, w⁆ +
    (3 : ℂ) • ⁅F, ⁅F, x⁆⁆ - ⁅G, ⁅F, ⁅F, y⁆⁆⁆)
  have ht : Row t (l - 1) (0 + 1) := by
    intro a b
    simp only [t, lie_smul, lie_add, lie_sub, rowF hw a b, rowF hFx a b,
      rowG (rowF hFy) a b]
    module
  have hAt : ⁅A, t⁆ = (-2 : ℂ) • w := by
    have hGF : ⁅G, ⁅F, y⁆⁆ = (2 : ℂ) • ⁅F, x⁆ - ((l : ℂ) + 4) • w := by
      rw [← hrel]
      abel
    have hFw := actAF hw
    change ⁅A, ⁅F, w⁆⁆ = _ + ⁅F, x⁆ at hFw
    have hFFx := actAF hFx
    rw [hAFx, lie_smul] at hFFx
    have hFFy := actAF hFy
    rw [hAFy, lie_smul] at hFFy
    dsimp only [t]
    rw [lie_smul, lie_sub, lie_add, lie_smul, lie_smul, hFw, hFFx, actAG, hFFy,
      lie_add, lie_smul, lie_smul, hGF]
    rw [inv_smul_eq_iff₀ hd]
    dsimp only [d]
    module
  have hBt : ⁅B, t⁆ = 0 := by
    dsimp only [t]
    rw [lie_smul, lie_sub, lie_add, lie_smul, lie_smul, actBF, hwB, lie_zero, actBF,
      actBF, actBG (rowF hFy), actBF, actBF, hBy, lie_zero, lie_zero, lie_zero]
    change _ • (_ • (0 : T) + (3 : ℂ) • ⁅F, ⁅F, y⁆⁆ - _) = 0
    module
  refine ⟨t, -⁅G, t⁆, ht, ?_, hAt, hBt, ?_, ?_⟩
  · intro a b
    rw [lie_neg, rowG ht a b]
    module
  · rw [lie_neg, actAG, hAt, lie_smul, hGw, smul_zero, neg_zero]
  · rw [lie_neg, actBG ht, hBt, lie_zero, add_zero, zero_add, one_smul]

private theorem oneCoefficients [Module.Finite ℂ T] (l : ℕ) (hl : 1 ≤ l) (w : T)
    (hw : Row w l 1) (hwB : ⁅B, w⁆ = 0)
    (hAx : ⁅A, ⁅A, w⁆⁆ = 0) (hBx : ⁅B, ⁅A, w⁆⁆ = 0)
    (unique : ∀ z : T, Row z l 1 → ⁅A, z⁆ = 0 → ⁅B, z⁆ = 0 → z = 0) :
    ∃ t s : T, Row t (l - 1) (1 + 1) ∧ Row s (l - 1) (1 - 1) ∧
      ⁅A, t⁆ = (-2 : ℂ) • w ∧ ⁅B, t⁆ = 0 ∧ ⁅A, s⁆ = 0 ∧ ⁅B, s⁆ = -t := by
  let x := ⁅A, w⁆
  change ⁅A, x⁆ = 0 at hAx
  change ⁅B, x⁆ = 0 at hBx
  have hx : Row x (l + 1) 0 := by simpa using rowA hw
  have hGx := lowerZero hx hBx
  have hFx : ⁅F, x⁆ = ((l : ℂ) + 1) • w := by
    apply sub_eq_zero.mp
    apply unique
    · intro a b
      rw [lie_sub, rowF hx a b, lie_smul, hw a b]
      module
    · rw [lie_sub, actAF hx, hAx, lie_zero, lie_smul]
      change _ - ((l : ℂ) + 1) • x = 0
      module
    · rw [lie_sub, actBF, hBx, lie_zero, lie_smul, hwB, smul_zero, sub_self]
  have hl₀ : (l : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
  have hl₁ : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (show l + 1 ≠ 0 by omega)
  let t := (l : ℂ)⁻¹ • (-⁅F, w⁆)
  have ht : Row t (l - 1) (1 + 1) := by
    intro a b
    dsimp only [t]
    rw [lie_smul, lie_neg, rowF hw a b]
    module
  have hAt : ⁅A, t⁆ = (-2 : ℂ) • w := by
    dsimp only [t]
    rw [lie_smul, lie_neg, actAF hw, inv_smul_eq_iff₀ hl₀]
    change -(_ + ⁅F, x⁆) = _
    rw [hFx]
    module
  have hBt : ⁅B, t⁆ = 0 := by
    dsimp only [t]
    rw [lie_smul, lie_neg, actBF, hwB, lie_zero, neg_zero, smul_zero]
  clear_value t
  refine ⟨t, (- (1 / 2 : ℂ)) • ⁅G, t⁆ + ((l : ℂ) + 1)⁻¹ • ⁅R, x⁆,
    ht, ?_, hAt, hBt, ?_, ?_⟩
  · intro a b
    rw [lie_add, lie_smul, lie_smul, rowG ht a b, rowR hx a b]
    module
  · have hAR : ⁅A, ⁅R, x⁆⁆ = -(((l : ℂ) + 1) • ⁅G, w⁆) := by
      rw [leibniz_lie, rootBrackets.2.2.2, neg_lie, hAx, lie_zero, add_zero,
        lie_lie, hGx, lie_zero, sub_zero, hFx, lie_smul]
    rw [lie_add, lie_smul, lie_smul, actAG, hAt, lie_smul, hAR, smul_neg,
      inv_smul_smul₀ hl₁]
    module
  · rw [lie_add, lie_smul, actBG ht, hBt, lie_zero, lie_smul,
      leibniz_lie B R, rootBrackets.2.2.1, zero_lie, hBx, lie_zero]
    module

/-- The five weight vectors in the space of trace-zero symplectic
self-adjoint endomorphisms. The order of the planes is (1,0). -/
private def Y : Fin 5 → exchangeMatrix (Fin 2)
  | 0 => single (.inl 0) (.inr 1) 1 - single (.inl 1) (.inr 0) 1
  | 1 => single (.inl 1) (.inl 0) 1 + single (.inr 0) (.inr 1) 1
  | 2 => exchangeDiagonal
  | 3 => (-2 : ℂ) • (single (.inl 0) (.inl 1) 1 + single (.inr 1) (.inr 0) 1)
  | 4 => (-2 : ℂ) • (single (.inr 0) (.inl 1) 1 - single (.inr 1) (.inl 0) 1)

set_option maxHeartbeats 1800000 in
private theorem Ymem (i : Fin 5) : Y i ∈ P := by
  constructor
  · apply (mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
    change (Y i).transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * Y i
    fin_cases i <;> ext (j | j) (k | k) <;> fin_cases j <;> fin_cases k <;>
      norm_num [Y, exchangeDiagonal, Matrix.J, Matrix.fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single, Matrix.diagonal,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  · change (Y i).trace = 0
    fin_cases i <;> norm_num [Y, exchangeDiagonal, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.single, Matrix.diagonal, Matrix.smul_apply, smul_eq_mul]

private def p (i : Fin 5) : P := ⟨Y i, Ymem i⟩

private theorem trP :
    exchangeFirstPlaneTrace (p 0).val = 0 ∧ exchangeFirstPlaneTrace (p 1).val = 0 ∧
    exchangeFirstPlaneTrace (p 2).val = 2 ∧ exchangeFirstPlaneTrace (p 3).val = 0 ∧
    exchangeFirstPlaneTrace (p 4).val = 0 := by
  have h (i : Fin 5) : exchangeFirstPlaneTrace (p i).val =
      Y i (.inl 0) (.inl 0) + Y i (.inr 0) (.inr 0) := rfl
  norm_num [h, Y, exchangeDiagonal, Matrix.diagonal, Matrix.single]

set_option maxHeartbeats 1800000 in
private theorem weightP (a b : ℂ) :
    ⁅exchangeH a b, p 0⁆ = (a + b) • p 0 ∧ ⁅exchangeH a b, p 1⁆ = (a - b) • p 1 ∧
    ⁅exchangeH a b, p 2⁆ = 0 ∧ ⁅exchangeH a b, p 3⁆ = (b - a) • p 3 ∧
    ⁅exchangeH a b, p 4⁆ = (-a - b) • p 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp only [LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket_of_module,
      LieSubmodule.coe_smul, LieSubmodule.coe_zero, Ring.lie_def, exchangeH, exchangeCartan] <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    norm_num [p, Y, exchangeDiagonal, Matrix.single, Matrix.diagonal, Matrix.smul_apply,
      smul_eq_mul] <;> ring

set_option maxHeartbeats 1800000 in
private theorem actionA :
    ⁅A, p 0⁆ = 0 ∧ ⁅A, p 1⁆ = 0 ∧ ⁅A, p 2⁆ = (2 : ℂ) • p 1 ∧
    ⁅A, p 3⁆ = (2 : ℂ) • p 2 ∧ ⁅A, p 4⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp only [LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket_of_module,
      LieSubmodule.coe_smul, LieSubmodule.coe_zero, Ring.lie_def] <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exchangeE, exchangePositiveRoot, p, Y, exchangeDiagonal, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single, Matrix.diagonal,
      Matrix.smul_apply, smul_eq_mul]

set_option maxHeartbeats 1800000 in
private theorem actionB :
    ⁅B, p 0⁆ = 0 ∧ ⁅B, p 1⁆ = p 0 ∧ ⁅B, p 2⁆ = 0 ∧
    ⁅B, p 3⁆ = 0 ∧ ⁅B, p 4⁆ = p 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp only [LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket_of_module,
      LieSubmodule.coe_zero, Ring.lie_def] <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exchangeE, exchangePositiveRoot, p, Y, exchangeDiagonal, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single, Matrix.diagonal,
      Matrix.smul_apply, smul_eq_mul]

private theorem highestTensor (l k : ℂ) (w : T) (hw : Row w l k)
    (hwB : ⁅B, w⁆ = 0) (hAx : ⁅A, ⁅A, w⁆⁆ = 0)
    (hAy : ⁅A, ⁅B, ⁅A, w⁆⁆⁆ = 0) (hBy : ⁅B, ⁅B, ⁅A, w⁆⁆⁆ = 0)
    (t s : T) (ht : Row t (l - 1) (k + 1)) (hs : Row s (l - 1) (k - 1))
    (hat : ⁅A, t⁆ = (-2 : ℂ) • w) (hbt : ⁅B, t⁆ = 0)
    (has : ⁅A, s⁆ = 0) (hbs : ⁅B, s⁆ = -t) :
    ∃ z : P ⊗[ℂ] T, exchangeTraceCoefficient (LinearMap.id : T →ₗ[ℂ] T) z = (2 : ℂ) • w ∧
      Row z l k ∧ ⁅A, z⁆ = 0 ∧ ⁅B, z⁆ = 0 := by
  let x := ⁅A, w⁆
  let y := ⁅B, x⁆
  let z := p 0 ⊗ₜ[ℂ] s + p 1 ⊗ₜ[ℂ] t + p 2 ⊗ₜ[ℂ] w -
    (1 / 2 : ℂ) • (p 3 ⊗ₜ[ℂ] x) + (1 / 2 : ℂ) • (p 4 ⊗ₜ[ℂ] y)
  have lieHalf (X : exchangeLie) (u : P ⊗[ℂ] T) :
      ⁅X, (1 / 2 : ℂ) • u⁆ = (1 / 2 : ℂ) • ⁅X, u⁆ := lie_smul (1 / 2 : ℂ) X u
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := trP
    simp only [z, map_add, map_sub, map_smul, exchangeTraceCoefficient_tmul,
      LinearMap.id_apply, h₀, h₁, h₂, h₃, h₄, zero_smul, smul_zero, zero_add, sub_zero, add_zero]
  · intro a b
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := weightP a b
    simp only [z, y, x, lie_add, lie_sub, lieHalf, TensorProduct.LieModule.lie_tmul_right,
      h₀, h₁, h₂, h₃, h₄, hs a b, ht a b, hw a b, rowA hw a b, rowB (rowA hw) a b,
      TensorProduct.zero_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := actionA
    simp only [z, y, x, lie_add, lie_sub, lieHalf, TensorProduct.LieModule.lie_tmul_right,
      h₀, h₁, h₂, h₃, h₄, has, hat, hAx, hAy, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := actionB
    simp only [z, y, x, lie_add, lie_sub, lieHalf, TensorProduct.LieModule.lie_tmul_right,
      h₀, h₁, h₂, h₃, h₄, hbs, hbt, hwB, hBy, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.tmul_neg]
    module

end ReverseExchange

open ReverseExchange

/-- On either additional exchange row the lowest row occurs in the noncompact
tensor product with prescribed partial trace on the given fibre vector. -/
theorem exchangeReverseHighest
    {T : Type*} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] [Nontrivial T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    [LieModule.IsIrreducible ℂ exchangeLie T]
    (l k : ℕ) (hk : k ≤ 1) (hkl : k ≤ l)
    (v : T) (hv : v ≠ 0)
    (hvH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ =
      (((l + 1 : ℕ) : ℂ) * a + ((1 - k : ℕ) : ℂ) * b) • v)
    (hvA : ⁅exchangeE 0, v⁆ = 0) (hvB : ⁅exchangeE 1, v⁆ = 0)
    (w : T) (hw : w ≠ 0)
    (hwH : ∀ a b : ℂ, ⁅exchangeH a b, w⁆ = ((l : ℂ) * a + (k : ℂ) * b) • w)
    (hwB : ⁅exchangeE 1, w⁆ = 0) :
    ∃ z : exchangeNoncompact (Fin 2) ⊗[ℂ] T,
      exchangeTraceCoefficient (LinearMap.id : T →ₗ[ℂ] T) z = (2 : ℂ) • w ∧
      (∀ a b : ℂ, ⁅exchangeH a b, z⁆ = ((l : ℂ) * a + (k : ℂ) * b) • z) ∧
      ⁅exchangeE 0, z⁆ = 0 ∧ ⁅exchangeE 1, z⁆ = 0 := by
  obtain ⟨hAx, hAy, hBy, hOne⟩ := upperVanish l k hk v hv hvH hvA hvB w hwH
  have unique (z : T) (hz : Row z l k) (ha : ⁅A, z⁆ = 0) (hb : ⁅B, z⁆ = 0) : z = 0 := by
    by_contra hn
    have he := exchangeHighest_independent_weight_bounds ![l, k] z v hn hv
      hz ha hb (1 - k) (l + 1) (by simpa using hvH 1 0) (by simpa using hvH 0 1)
    exact Nat.not_succ_le_self l he.1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    simp only [Nat.cast_zero, Nat.cast_one] at unique hwH ⊢
  · obtain ⟨t, s, ht, hs, hat, hbt, has, hbs⟩ :=
      zeroCoefficients l w hwH hwB hAx hAy hBy unique
    exact highestTensor l 0 w hwH hwB hAx hAy hBy t s ht hs hat hbt has hbs
  · obtain ⟨t, s, ht, hs, hat, hbt, has, hbs⟩ :=
      oneCoefficients l hkl w hwH hwB hAx (hOne rfl) unique
    exact highestTensor l 1 w hwH hwB hAx hAy hBy t s ht hs hat hbt has hbs

end ClassicalFPP.SectionFive
