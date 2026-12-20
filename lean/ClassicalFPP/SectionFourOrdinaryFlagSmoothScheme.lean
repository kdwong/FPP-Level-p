import ClassicalFPP.SectionFourSplitFlagSchemeTangent
import ClassicalFPP.SectionFourOrdinaryFlagLeviProjection

/-! The smooth flag parabolic for the chosen ordinary induction geometry. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace ClassicalFPP.SectionFour

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "C" => centralRealCartanChange s hs

/-- Conjugation to the mixed frame identifies the original flag parabolic
with the stabilizer of the signed diagonal flag. -/
def centralRealSplitFlagMixedEquiv (x : Fin n → ℝ) :
    centralRealSplitFlagParabolic hs x ≃* symplecticSplitFlagParabolic x := by
  let f := MulAut.conj ((C)⁻¹)
  refine MulEquiv.ofBijective (f.toMonoidHom.subgroupComap (symplecticSplitFlagParabolic x)) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · intro b
    let a := f.symm b.val
    have ha : f a ∈ symplecticSplitFlagParabolic x := by
      rw [show f a = b.val from f.apply_symm_apply b.val]
      exact b.property
    exact ⟨⟨a, ha⟩, Subtype.ext (f.apply_symm_apply b.val)⟩

variable {x : Fin n → ℝ} (S : SplitFlagSmoothScheme x)

/-- The real points of the smooth parabolic scheme, in the original
defining basis of the central inducing datum. -/
def SplitFlagSmoothScheme.originalParabolicRealEquiv :
    (pt ⟶ (S.parabolic : Grp (Over Base)).X) ≃* centralRealSplitFlagParabolic hs x :=
  S.parabolicRealEquiv.trans (centralRealSplitFlagMixedEquiv hs x).symm

/-- Conjugating the original defining matrix to the mixed frame gives
the defining matrix of the real point of the split flag scheme. -/
theorem SplitFlagSmoothScheme.originalParabolicRealEquiv_mixedMatrix
    (p : pt ⟶ (S.parabolic : Grp (Over Base)).X) :
    ((C)⁻¹).val * (S.originalParabolicRealEquiv hs p).val.val * (C).val =
      (S.parabolicRealEquiv p).val.val := by
  let e := centralRealSplitFlagMixedEquiv hs x
  have h := congrArg (fun q : symplecticSplitFlagParabolic x ↦ q.val.val)
    (e.apply_symm_apply (S.parabolicRealEquiv p))
  change ((C)⁻¹).val * (S.originalParabolicRealEquiv hs p).val.val * (((C)⁻¹)⁻¹).val = _ at h
  simpa only [inv_inv] using h

/-- In the original flag the prescribed Levi retraction is the real point
map of the algebraic retraction, with its target in the mixed frame. -/
theorem SplitFlagSmoothScheme.retraction_original_real_apply
    (p : pt ⟶ (S.parabolic : Grp (Over Base)).X) :
    S.leviRealEquiv (realGroupHom S.retraction p) =
      centralRealSplitFlagLeviRetraction hs x (S.originalParabolicRealEquiv hs p) := by
  rw [S.retraction_real_apply]
  change splitFlagLeviRetraction x (S.parabolicRealEquiv p) =
    splitFlagLeviRetraction x ((centralRealSplitFlagMixedEquiv hs x)
      ((centralRealSplitFlagMixedEquiv hs x).symm (S.parabolicRealEquiv p)))
  rw [MulEquiv.apply_symm_apply]

section ChosenInduction

variable {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The actual ordinary grading of the specified induction determines a
real flag whose parabolic, Levi, and retraction have the smooth algebraic
realization above. The choice uses the grading alone. -/
theorem centralOrdinary_exists_flagSmoothScheme
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    ∃ y : centralSplitFunctions s hs,
      J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y ∧
      Nonempty (SplitFlagSmoothScheme y.val) := by
  obtain ⟨y, hy⟩ := centralOrdinaryGrading_exists_realSplit hs hpos mu hmu hlen hform J
  exact ⟨y, hy, exists_splitFlagSmoothScheme y.val⟩

/-- The tangent of the smooth real parabolic is the real form of the
parabolic Lie algebra in the chosen ordinary induction. -/
def centralOrdinarySchemeRealLieEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (y : centralSplitFunctions s hs)
    (hy : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y)
    (F : SplitFlagSmoothScheme y.val) : F.RealParabolicLie ≃ₗ⁅ℝ⁆ J.outerRealParabolic :=
  F.parabolicRealLieEquiv.trans
    (centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J y hy).symm

end ChosenInduction

end ClassicalFPP.SectionFour
