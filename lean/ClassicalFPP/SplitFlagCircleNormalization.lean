import ClassicalFPP.SplitRelativeFlag
import ClassicalFPP.SectionFourZeroSignWallCircle

/-! Rank-one restriction at a wall between lines, or at a single end
line. Both descriptions include all spectator factors. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

variable {d d' c u : Fin n → ℝ} {p q : Fin n ⊕ Fin n}

/-- The two signed axes of an active real root are singletons in
the fine Levi. Every root of the coarse Levi outside the fine Levi
has this same set of unsigned indices. This includes long roots. -/
structure RealSplitWall (d d' c : Fin n → ℝ) (p q : Ax) : Prop where
  before : w d p < w d q
  after : w d' q < w d' p
  together : w c p = w c q
  left : ∀ i, w d i = w d p → i = p
  right : ∀ i, w d i = w d q → i = q
  support : ∀ i j, w c i = w c j → w d i < w d j →
    zeroSignWallActiveAxes i j = zeroSignWallActiveAxes p q

theorem RealSplitWall.distinct (h : RealSplitWall d d' c p q) : p ≠ q :=
  fun e ↦ h.before.ne (congrArg _ e)

/-- The coroot coordinate in the convention of the ordinary split
induction. A long root has twice the single coordinate as root value. -/
def realSplitCorootValue (u : Fin n → ℝ) (p q : Ax) : ℝ :=
  (w u q - w u p) / (if Sum.elim id id p = Sum.elim id id q then 2 else 1)

theorem realSplitCorootValue_pos (h : 0 < w u q - w u p) :
    0 < realSplitCorootValue u p q :=
  div_pos h (by split <;> norm_num)

theorem RealSplitWall.of_regular
    (hd : Function.Injective (w d))
    (h : w d p < w d q) (h' : w d' q < w d' p) (hc : w c p = w c q)
    (he : ∀ i j, i ≠ j → w c i = w c j → ∀ k : Fin n,
      (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id i ∨ k = Sum.elim id id j)) :
    RealSplitWall d d' c p q := by
  refine ⟨h, h', hc, fun _ h ↦ hd h, fun _ h ↦ hd h, ?_⟩
  intro i j hij hlt
  ext k
  simpa only [zeroSignWallActiveAxes, Finset.mem_insert, Finset.mem_singleton] using
    (he i j (fun e ↦ hlt.ne (congrArg _ e)) hij k).symm

theorem RealSplitWall.of_crossings
    (h : w d p < w d q) (h' : w d' q < w d' p) (hc : w c p = w c q)
    (hl : ∀ i, w d i = w d p → i = p)
    (hr : ∀ i, w d i = w d q → i = q)
    (he : ∀ i j, w c i = w c j → w d i < w d j →
      (i = p ∧ j = q) ∨ (i = oppositeSignedSplitAxis q ∧ j = oppositeSignedSplitAxis p)) :
    RealSplitWall d d' c p q := by
  refine ⟨h, h', hc, hl, hr, ?_⟩
  intro i j hij hlt
  rcases he i j hij hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have opp (i : Ax) : Sum.elim id id (oppositeSignedSplitAxis i) = Sum.elim id id i := by
      cases i <;> rfl
    ext k
    simp only [zeroSignWallActiveAxes, Finset.mem_insert, Finset.mem_singleton, opp, or_comm]

/-- A compact degree in the fundamental interval and the required
value of the inducing representation at the half turn. -/
structure FundamentalCircleDegree {D : SplitFibre d} (R : SplitStage D c)
    (h : RealSplitWall d d' c p q) (a : ℤ) : Prop where
  bound : |a| ≤ 1
  sign : ∃ t : D.C →ₐ[ℂ] ℂ, zeroSignWallCirclePoint c h.together h.distinct (-1) =
      t.comp R.data.parabolicData.compact.coordinate.toAlgHom ∧
    ∀ z, atPoint t D.module.coaction z = (-1 : ℂ) ^ a • z

/-- Normalization in the unreflected compact realization. In the
odd series the degree-one and degree-minus-one evaluations therefore
have the same normalization. -/
def NormalizedOnCircle {W : Type} [AddCommGroup W] [Module ℂ W]
    {D : SplitFibre d} {D' : SplitFibre d'}
    (R : SplitStage D c) (S : SplitStage D' c)
    (j : D.module.V ≃ₗ[ℂ] W) (j' : D'.module.V ≃ₗ[ℂ] W)
    (T : R.standard ⟶ S.standard) : Prop :=
  ∀ {p q : Ax} (h : RealSplitWall d d' c p q) (a : ℤ),
    FundamentalCircleDegree R h a →
      let J := zeroSignFlagWallRankOneLieHom c h.together h.distinct
      ∀ x ∈ (R.standard.action (J RealPlane.planeH)).eigenspace (a : ℂ),
        j' (S.evaluation (Representations.linearMap T x)) = j (R.evaluation x)

end ClassicalFPP.SectionFour
