import ClassicalFPP.SectionFourPrescribedSignDeformationDetection
import ClassicalFPP.SectionFourZeroSignPrincipalDetection
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOrdinaryFactorExponents
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.SectionFourZeroPrincipalHaarTrace
import ClassicalFPP.SectionFourMovingRankOneParameters
import ClassicalFPP.SectionFourZeroPrincipalStages

/-! The prescribed ordinary Harish–Chandra modules on the moving-sign ray. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private theorem shiftedExponent_eq_zero_iff (x a v : ℝ) (ha : 0 < a) (hv : 0 ≤ v) :
    x + (if a ≤ x then v else 0) = 0 ↔ x = 0 := by
  by_cases hx : a ≤ x
  · have hpos := ha.trans_le hx
    simp only [if_pos hx, (add_pos_of_pos_of_nonneg hpos hv).ne', hpos.ne']
  · rw [if_neg hx, add_zero]

section Planes

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hp : 0 < s)
  (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P" => originalSymplecticCartanPair r

/-- The moving set consists of the ordinary lines whose actual exponent
is at least the upper endpoint of the spectral gap. -/
def centralSignRayLines (ν : Module.Dual ℂ (G).splitSpace) (h : ℝ) : Finset L :=
  Finset.univ.filter fun i : L ↦ h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val

@[simp] theorem mem_centralSignRayLines (ν : Module.Dual ℂ (G).splitSpace) (h : ℝ) (i : L) :
    i ∈ centralSignRayLines hs hp η hη hlen hform ν h ↔
      h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val := by
  simp [centralSignRayLines]

/-- Ordinary induction for the actual fixed parabolic and fibre, with
the common real increment on the moving lines. -/
def centralSignOrdinaryRay
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (Z : PairModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) (h : ℝ) (v : ℝ) : PairModule.{0} (P).algebraicPair :=
  J.data.ordinaryFrom Z
    (ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
      (centralSignRayLines hs hp η hη hlen hform ν h))

@[simp] theorem centralSignOrdinaryRay_zero
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (Z : PairModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) (h : ℝ) :
    centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0 = J.data.ordinaryFrom Z ν := by
  simp [centralSignOrdinaryRay]

/-- The ordinary induced partner at the opposite real parameter, in the
same parabolic realization as the normalized invariant pairing. -/
def centralSignOppositeOrdinaryRay
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (Z : PairModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) (h v : ℝ) : PairModule.{0} (P).algebraicPair :=
  J.data.ordinaryFrom Z
    (-(ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
      (centralSignRayLines hs hp η hη hlen hform ν h)))

/-- Source and target of the algebraic long operator after transport to
the ordinary realization of the opposite-parameter partner. -/
abbrev CentralSignLongIntertwiner
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (Z : PairModule.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) (h v : ℝ) :=
  centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v ⟶
    centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v

/-- Equation (4.1) on the ordinary line coordinates of the prescribed ray. -/
theorem centralSignRay_line_exponent (ν : Module.Dual ℂ (G).splitSpace)
    (h v : ℝ) (i : L) :
    centralOrdinaryFactorExponent hs hp η hη hlen hform
        (ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
          (centralSignRayLines hs hp η hη hlen hform ν h)) i.val =
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val +
        if h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val then v else 0 := by
  let E := centralSignRayLines hs hp η hη hlen hform ν h
  have hmem : i.val ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ i ∈ E := by
    constructor
    · intro hi
      obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hi
      exact (Subtype.ext he : k = i) ▸ hk
    · intro hi
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have htest := hmem.trans (mem_centralSignRayLines hs hp η hη hlen hform ν h i)
  rw [centralOrdinaryFactorExponent_add_movingLineDirection hs hp η hη hlen hform]
  by_cases hi : h ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val
  · rw [if_pos (htest.mpr hi), if_pos hi, Complex.ofReal_re]
  · rw [if_neg (mt htest.mp hi), if_neg hi]

/-- All discrete-plane exponents stay fixed on the same ray. -/
theorem centralSignRay_plane_exponent (ν : Module.Dual ℂ (G).splitSpace)
    (h v : ℝ) (i : Fin (r - s)) (hi : i.val < s) :
    centralOrdinaryFactorExponent hs hp η hη hlen hform
        (ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
          (centralSignRayLines hs hp η hη hlen hform ν h)) i =
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν i := by
  have hnot : i ∉ (centralSignRayLines hs hp η hη hlen hform ν h).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm
    have he : k.val = i := hk
    have hge : s ≤ k.val.val := k.property
    exact (not_lt_of_ge (he ▸ hge)) hi
  rw [centralOrdinaryFactorExponent_add_movingLineDirection hs hp η hη hlen hform,
    if_neg hnot, add_zero]

/-- The discrete planes are fixed, and a moving line remains strictly
positive. Thus the zero-exponent block is the same all along the ray. -/
theorem centralSignRay_zero_exponents (ν : Module.Dual ℂ (G).splitSpace)
    (a v : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (i : Fin (r - s)) :
    centralOrdinaryFactorExponent hs hp η hη hlen hform
        (ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
          (centralSignRayLines hs hp η hη hlen hform ν a)) i = 0 ↔
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν i = 0 := by
  by_cases hi : i.val < s
  · rw [centralSignRay_plane_exponent hs hp η hη hlen hform ν a v i hi]
  · rw [centralSignRay_line_exponent hs hp η hη hlen hform ν a v
      (⟨i, Nat.le_of_not_gt hi⟩ : L)]
    exact shiftedExponent_eq_zero_iff _ a v ha hv

/-- The same real Langlands parabolic and the same full compact Levi
occur at all points of the ray. The flag is defined by the continuous
parameter of the prescribed ordinary datum. -/
theorem centralSignRay_Langlands_flag_constant
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (h v : ℝ) (hh : 0 < h) (hv : 0 ≤ v)
    (hn : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν q < h) :
    let x₀ := centralOrdinaryParameterRow hs hp η hη hlen hform J ν
    let x := centralOrdinaryParameterRow hs hp η hη hlen hform J
      (ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
        (centralSignRayLines hs hp η hη hlen hform ν h))
    centralRealSplitFlagParabolic hs x = centralRealSplitFlagParabolic hs x₀ ∧
    centralRealSplitFlagParabolic hs x ⊓ centralRealSplitFlagParabolic hs (-x) =
      centralRealSplitFlagParabolic hs x₀ ⊓ centralRealSplitFlagParabolic hs (-x₀) := by
  intro x₀ x
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  have hlt (i j : Fin r ⊕ Fin r) : w x i < w x j ↔ w x₀ i < w x₀ j :=
    centralOrdinary_signed_order_along_moving_ray hs hp η hη hlen hform J ν h v hh hv hn hplane i j
  have heq (i j : Fin r ⊕ Fin r) : w x i = w x j ↔ w x₀ i = w x₀ j := by
    constructor
    · intro h
      exact le_antisymm (le_of_not_gt (fun a ↦ (ne_of_gt ((hlt j i).mpr a)) h))
        (le_of_not_gt (fun a ↦ (ne_of_lt ((hlt i j).mpr a)) h))
    · intro h
      exact le_antisymm (le_of_not_gt (fun a ↦ (ne_of_gt ((hlt j i).mp a)) h))
        (le_of_not_gt (fun a ↦ (ne_of_lt ((hlt i j).mp a)) h))
  exact ⟨le_antisymm
      (centralRealSplitFlagParabolic_le_of_signedComparisons hs _ _ (fun i j h ↦ (hlt i j).mpr h))
      (centralRealSplitFlagParabolic_le_of_signedComparisons hs _ _ (fun i j h ↦ (hlt i j).mp h)),
    centralRealSplitFlagLevi_eq_of_signed_eq hs x₀ x heq⟩

end Planes

section Lines

variable {r j : ℕ}

/-- The moving set for the ordinary principal series in the absence of planes. -/
def zeroSignRayLines (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re

@[simp] theorem mem_zeroSignRayLines (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ) (i : Fin r) :
    i ∈ zeroSignRayLines ν h ↔ h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re := by
  simp [zeroSignRayLines]

def zeroSignOrdinaryRay (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ) (v : ℝ) :
    PairModule.{0} (originalSymplecticCartanPair r).algebraicPair :=
  (originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val)
    (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h))

@[simp] theorem zeroSignOrdinaryRay_zero (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h : ℝ) :
    zeroSignOrdinaryRay S ν h 0 =
      (originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν := by
  simp [zeroSignOrdinaryRay]

/-- The corresponding opposite-parameter partner when there are no
discrete planes. -/
def zeroSignOppositeOrdinaryRay (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ) :
    PairModule.{0} (originalSymplecticCartanPair r).algebraicPair :=
  (originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val)
    (-(ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)))

/-- Source and target of the algebraic long operator for the line-only ray. -/
abbrev ZeroSignLongIntertwiner (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ) :=
  zeroSignOrdinaryRay S ν h v ⟶ zeroSignOppositeOrdinaryRay S ν h v

/-- Equation (4.1) for the ordinary principal series. -/
theorem zeroSignRay_line_exponent (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ) (i : Fin r) :
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re =
      (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re +
        if h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re then v else 0 := by
  rw [zeroSplitCoordinate_add_movingLineDirection, Complex.add_re]
  by_cases hi : i ∈ zeroSignRayLines ν h
  · simp only [if_pos hi, if_pos ((mem_zeroSignRayLines ν h i).mp hi), Complex.ofReal_re]
  · simp only [if_neg hi, if_neg (mt (mem_zeroSignRayLines ν h i).mpr hi), Complex.zero_re]

/-- In the line-only case the zero-exponent block is likewise fixed. -/
theorem zeroSignRay_zero_exponents (ν : Module.Dual ℂ (Fin r → ℂ))
    (a v : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (i : Fin r) :
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν a)) i).re = 0 ↔
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re = 0 := by
  rw [zeroSignRay_line_exponent]
  exact shiftedExponent_eq_zero_iff _ a v ha hv

/-- The full signed order of the line exponents is unchanged along the
ray. In particular the zero block and every positive equality block
used for the tempered inducing Levi are fixed. -/
theorem zeroSignRay_signed_order (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hh : 0 < h) (hv : 0 ≤ v)
    (hν : ∀ i, 0 ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re) :
    let x₀ := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re
    ∀ p q : Fin r ⊕ Fin r,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x₀ p < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x₀ q := by
  intro x₀ x p q
  let F (a : ℝ) := a + (if h ≤ a then v else if a ≤ -h then -v else 0)
  have hF : StrictMono F := by
    intro a b hab
    dsimp only [F]
    split_ifs <;> linarith
  have hx (i : Fin r) : x i = x₀ i + (if h ≤ x₀ i then v else 0) :=
    zeroSignRay_line_exponent ν h v i
  have he (k : Fin r ⊕ Fin r) : OrdinaryInduction.splitDiagonalWeights (R := ℝ) x k =
      F (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x₀ k) := by
    cases k with
    | inl i =>
      change x i = F (x₀ i)
      have hi : 0 ≤ x₀ i := hν i
      rw [hx]
      simp only [F, if_neg (show ¬ x₀ i ≤ -h by linarith)]
    | inr i =>
      change -x i = F (-x₀ i)
      have hi : 0 ≤ x₀ i := hν i
      rw [hx]
      simp only [F, if_neg (show ¬ h ≤ -x₀ i by linarith), neg_le_neg_iff]
      split_ifs <;> ring
  rw [he p, he q, hF.lt_iff_lt]

/-- Equality of nonnegative line exponents therefore defines a fixed
partition along the line-only ray. -/
theorem zeroSignRay_equal_exponents (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hh : 0 < h) (hv : 0 ≤ v)
    (hν : ∀ i, 0 ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re)
    (i j : Fin r) :
    let ν' := ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν' i).re =
      (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν' j).re ↔
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re =
      (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).re := by
  intro ν'
  have hij := zeroSignRay_signed_order ν h v hh hv hν (.inl i) (.inl j)
  have hji := zeroSignRay_signed_order ν h v hh hv hν (.inl j) (.inl i)
  refine ⟨fun he ↦ le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_),
    fun he ↦ le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · exact fun hlt ↦ (ne_of_lt (hji.mpr hlt)) he.symm
  · exact fun hlt ↦ (ne_of_lt (hij.mpr hlt)) he
  · exact fun hlt ↦ (ne_of_lt (hji.mp hlt)) he.symm
  · exact fun hlt ↦ (ne_of_lt (hij.mp hlt)) he

/-- The real parameter of the minimal ordinary family stays in its
closed positive chamber. -/
theorem zeroSignRay_dominant (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hh : 0 < h) (hv : 0 ≤ v) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν) :
    OrdinaryInduction.ZeroFinePrincipalData.IsDominant
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) := by
  refine ⟨fun i j hij ↦ le_of_not_gt ?_, fun i ↦ ?_⟩
  · intro hlt
    have h := (zeroSignRay_signed_order ν h v hh hv hν.2 (.inl i) (.inl j)).mp hlt
    exact (not_lt_of_ge (hν.1 hij)) h
  · rw [zeroSignRay_line_exponent]
    apply add_nonneg (hν.2 i)
    split_ifs
    · exact hv
    · exact le_rfl

/-- The matrix parabolic and its Levi obtained by retaining all
equal-exponent blocks stay fixed along the line-only ray. -/
theorem zeroSignRay_Langlands_flag_constant (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hh : 0 < h) (hv : 0 ≤ v) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν) :
    let x₀ := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re
    lemma47SplitParabolicMatrixLie (S := ℂ) x = lemma47SplitParabolicMatrixLie (S := ℂ) x₀ ∧
    lemma47SplitLeviMatrixLie (S := ℂ) x = lemma47SplitLeviMatrixLie (S := ℂ) x₀ := by
  intro x₀ x
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
  let w₀ := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x₀
  have hlt (i j : Fin r ⊕ Fin r) : w i < w j ↔ w₀ i < w₀ j :=
    zeroSignRay_signed_order ν h v hh hv hν.2 i j
  have he (i j : Fin r ⊕ Fin r) : w i = w j ↔ w₀ i = w₀ j := by
    refine ⟨fun e ↦ le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_),
      fun e ↦ le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
    · exact fun h ↦ (ne_of_lt ((hlt j i).mpr h)) e.symm
    · exact fun h ↦ (ne_of_lt ((hlt i j).mpr h)) e
    · exact fun h ↦ (ne_of_lt ((hlt j i).mp h)) e.symm
    · exact fun h ↦ (ne_of_lt ((hlt i j).mp h)) e
  constructor
  · ext X
    change X.val.BlockTriangular (fun i ↦ -w i) ↔ X.val.BlockTriangular (fun i ↦ -w₀ i)
    exact ⟨fun hX {i j} hij ↦ hX (neg_lt_neg ((hlt i j).mpr (neg_lt_neg_iff.mp hij))),
      fun hX {i j} hij ↦ hX (neg_lt_neg ((hlt i j).mp (neg_lt_neg_iff.mp hij)))⟩
  · ext X
    rw [mem_lemma47SplitLeviMatrixLie, mem_lemma47SplitLeviMatrixLie]
    exact ⟨fun hX i j hij ↦ hX i j (fun h ↦ hij ((he i j).mp h)),
      fun hX i j hij ↦ hX i j (fun h ↦ hij ((he i j).mpr h))⟩

/-- A strict comparison in the dominant parameter row is strict in the
regular grading of the original minimal real parabolic. -/
theorem zeroPrincipal_signed_order_refines
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν) :
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    ∀ i j : Fin r ⊕ Fin r, OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading r) i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading r) j := by
  intro x i j hij
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
  let d := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading r)
  rcases i with i | i <;> rcases j with j | j
  · change x i < x j at hij
    have hs : j < i := lt_of_not_ge (fun h ↦ (not_lt_of_ge (hν.1 h)) hij)
    change (r : ℝ) - (i.val : ℝ) < (r : ℝ) - (j.val : ℝ)
    exact sub_lt_sub_left (by exact_mod_cast hs) _
  · change x i < -x j at hij
    linarith [hν.2 i, hν.2 j]
  · change -((r : ℝ) - (i.val : ℝ)) < (r : ℝ) - (j.val : ℝ)
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < r := by exact_mod_cast j.isLt
    linarith
  · change -x i < -x j at hij
    have hs : i < j := lt_of_not_ge (fun h ↦ (not_lt_of_ge (hν.1 h)) (neg_lt_neg_iff.mp hij))
    change -((r : ℝ) - (i.val : ℝ)) < -((r : ℝ) - (j.val : ℝ))
    exact neg_lt_neg (sub_lt_sub_left (by exact_mod_cast hs) _)

/-- The original minimal flag has no repeated signed diagonal entries. -/
theorem zeroPrincipalSplitGrading_signed_injective :
    Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading r)) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · change (r : ℝ) - i.val = (r : ℝ) - j.val at h
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)))
  · change (r : ℝ) - i.val = -((r : ℝ) - j.val) at h
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < r := by exact_mod_cast j.isLt
    linarith
  · change -((r : ℝ) - i.val) = (r : ℝ) - j.val at h
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < r := by exact_mod_cast j.isLt
    linarith
  · change -((r : ℝ) - i.val) = -((r : ℝ) - j.val) at h
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)))

/-- The original minimal symplectic parabolic refines the flag of a
dominant ordinary parameter, including at its zero and equality walls. -/
theorem zeroPrincipal_matrixFlag_le_LanglandsFlag
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν) :
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    lemma47SplitParabolicMatrixLie (S := ℂ) (zeroPrincipalSplitGrading r) ≤
      lemma47SplitParabolicMatrixLie (S := ℂ) x :=
  lemma47SplitParabolic_le_of_signed_order _ _ (zeroPrincipal_signed_order_refines ν hν)

/-- In the complementary gallery the signed difference exceeds one.
For opposite signs of the same axis, the normalized long-root
parameter is half the difference and also exceeds one. -/
theorem zeroSignRay_complementary_parameter_gt_one
    (ν : Module.Dual ℂ (Fin r → ℂ)) (ℓ h v : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hv : 0 ≤ v)
    (hfixed : ∀ i,
      let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
      0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x)) :
    let d := fun i ↦ if i ∈ zeroSignRayLines ν h then (1 : ℝ) else 0
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re
    ∀ p q : Fin r ⊕ Fin r,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p < OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q →
      1 < (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q - OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p) /
        (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) := by
  intro d x p q hpq
  have hhigh (i : Fin r) (hi : i ∈ zeroSignRayLines ν h) : h ≤ x i := by
    have hi' := (mem_zeroSignRayLines ν h i).mp hi
    change h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re
    rw [zeroSignRay_line_exponent, if_pos hi']
    linarith
  have hlow (i : Fin r) (hi : i ∉ zeroSignRayLines ν h) : 0 ≤ x i ∧ x i ≤ ℓ := by
    have hi' : ¬ h ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re :=
      fun h' ↦ hi ((mem_zeroSignRayLines ν h i).mpr h')
    change 0 ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re ∧ _
    have he : x i = (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re := by
      change (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
        (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re = _
      rw [zeroSignRay_line_exponent, if_neg hi', add_zero]
    change 0 ≤ x i ∧ x i ≤ ℓ
    rw [he]
    exact ⟨(hfixed i).1, (hfixed i).2.resolve_right hi'⟩
  rcases p with i | i <;> rcases q with j | j
  · change d i < d j at hpq
    have hi : i ∉ zeroSignRayLines ν h := by
      intro hi
      by_cases hj : j ∈ zeroSignRayLines ν h <;> norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
    have hj : j ∈ zeroSignRayLines ν h := by
      by_contra hj
      norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
    have hij : i ≠ j := fun e ↦ hi (e ▸ hj)
    change 1 < (x j - x i) / (if i = j then (2 : ℝ) else 1)
    rw [if_neg hij, div_one]
    linarith [(hlow i hi).2, hhigh j hj]
  · change d i < -d j at hpq
    by_cases hi : i ∈ zeroSignRayLines ν h <;> by_cases hj : j ∈ zeroSignRayLines ν h <;>
      norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
  · change -d i < d j at hpq
    change 1 < (x j - (-x i)) / (if i = j then (2 : ℝ) else 1)
    by_cases e : i = j
    · subst j
      have hi : i ∈ zeroSignRayLines ν h := by
        by_contra hi
        norm_num [d, hi, -mem_zeroSignRayLines] at hpq
      rw [if_pos rfl]
      linarith [hhigh i hi]
    · rw [if_neg e, div_one]
      by_cases hi : i ∈ zeroSignRayLines ν h <;> by_cases hj : j ∈ zeroSignRayLines ν h
      · linarith [hhigh i hi, hhigh j hj]
      · linarith [hhigh i hi, (hlow j hj).1]
      · linarith [(hlow i hi).1, hhigh j hj]
      · norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
  · change -d i < -d j at hpq
    have hi : i ∈ zeroSignRayLines ν h := by
      by_contra hi
      by_cases hj : j ∈ zeroSignRayLines ν h <;> norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
    have hj : j ∉ zeroSignRayLines ν h := by
      intro hj
      norm_num [d, hi, hj, -mem_zeroSignRayLines] at hpq
    have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
    change 1 < ((-x j) - (-x i)) / (if i = j then (2 : ℝ) else 1)
    rw [if_neg hij, div_one]
    linarith [hhigh i hi, (hlow j hj).2]

/-- The minimal line-only flag and the intermediate flag have the same
Levi. The first part reverses exactly the roots of the moving Levi. -/
theorem zeroSignRay_intermediate_blocks
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i, let a := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
      0 ≤ a ∧ (a ≤ ℓ ∨ h ≤ a)) :
    let d := fun i ↦ if i ∈ zeroSignRayLines ν h then (1 : ℝ) else 0
    let x := zeroPrincipalSplitGrading r
    let y := splitFlagIntermediate x d
    let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
    (∀ i j, w y i = w y j ↔ w x i = w x j) ∧
    ∀ i j, w x i < w x j →
      (w y j < w y i ↔ w d i = w d j) ∧ (w y i < w y j ↔ w d i < w d j) := by
  intro d x y w
  have hd (i : Fin r ⊕ Fin r) : w d i = -1 ∨ w d i = 0 ∨ w d i = 1 := by
    rcases i with i | i <;> by_cases hi : i ∈ zeroSignRayLines ν h <;>
      simp [d, w, OrdinaryInduction.splitDiagonalWeights, hi, -mem_zeroSignRayLines]
  have href (i j : Fin r ⊕ Fin r) (hij : w d i < w d j) : w x i < w x j := by
    apply zeroPrincipal_signed_order_refines ν hν i j
    let a := fun k ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν k).re
    let b := if Sum.elim id id i = Sum.elim id id j then (2 : ℝ) else 1
    have hb : 0 < b := by dsimp only [b]; split <;> norm_num
    have he : 1 < (w a j - w a i) / b := by
      simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
        zeroSignRay_complementary_parameter_gt_one ν ℓ h 0 hℓ hgap le_rfl hfixed i j hij
    have hf := (lt_div_iff₀ hb).mp he
    change w a i < w a j
    exact sub_pos.mp ((mul_pos zero_lt_one hb).trans hf)
  exact ⟨splitFlagIntermediate_same_blocks x d hd href,
    splitFlagIntermediate_crossings x d hd href⟩

/-- The inducing parameter of the line-only family stays real along the ray. -/
theorem zeroSignRay_parameter_real (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hν : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) :
    ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).im = 0 := by
  intro i
  rw [zeroSplitCoordinate_add_movingLineDirection, Complex.add_im, hν, zero_add]
  split_ifs <;> simp

/-- The shifted exponent on the signed row of the fixed Langlands flag. -/
def zeroSignRay_outerExponent (h v x : ℝ) : ℂ :=
  ((x + (if h ≤ x then v else if x ≤ -h then -v else 0) : ℝ) : ℂ)

theorem zeroSignRay_outerExponent_odd (h v : ℝ) (hh : 0 < h) (x : ℝ) :
    zeroSignRay_outerExponent h v (-x) = -zeroSignRay_outerExponent h v x := by
  unfold zeroSignRay_outerExponent
  rw [← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  split_ifs <;> linarith

theorem zeroSignRay_outerExponent_coordinate (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ)
    (hh : 0 < h) (hn : ∀ i, 0 ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) (i : Fin r) :
    (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) (Pi.single i 1) =
      zeroSignRay_outerExponent h v (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re := by
  let c := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
  apply Complex.ext
  · change (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate
      (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)) i).re = _
    rw [zeroSignRay_line_exponent]
    have hz : ¬ c ≤ -h := by linarith [hn i]
    simp only [zeroSignRay_outerExponent, Complex.ofReal_re, c, if_neg hz]
  · exact zeroSignRay_parameter_real ν h v hreal i

/-- The parameter on the fixed Langlands flag. Its exponent is zero
on the zero block and central on each nonzero block. -/
def zeroSignRay_outer_parameter (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ) :=
  let c := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
  zeroPrincipalStageParameter c (zeroSignRay_outerExponent h v)

theorem zeroSignRay_outer_parameter_restrict
    (ν : Module.Dual ℂ (Fin r → ℂ)) (h v : ℝ) (hh : 0 < h)
    (hn : ∀ i, 0 ≤ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) :
    let c := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    ∀ (hle : zeroSplitParabolic r ≤ lemma47OriginalSplitParabolicLie r c) (X : zeroSplitParabolic r),
      (zeroSignRay_outer_parameter ν h v).differential (LieSubalgebra.inclusion hle X) =
        (zeroSplitParameterCharacter r
          (ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h))).differential X := by
  intro c hle X
  exact zeroPrincipalStageParameter_restrict c _ (zeroSignRay_outerExponent_odd h v hh) _
    (zeroSignRay_outerExponent_coordinate ν h v hh hn hreal) hle X

end Lines

end ClassicalFPP.SectionFour
