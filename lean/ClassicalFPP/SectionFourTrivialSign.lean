import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourLemma47LineInducingWeight
import ClassicalFPP.SectionFourLemma47CompactPhase
import ClassicalFPP.SectionFourTrivialLineWeight

/-! The compact sign of a moving line in the enlarged inducing coefficient. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis n (Fin m) J I e d
local notation "P" => originalSymplecticCartanPair n
local notation "N" => lemma47SplitNormalizedData (n := n) w
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "probe" => lemma47LineSignProbe (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
local notation "productPoint" => lemma47SplitCompactProductPoint
  (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
local notation "coef" => lemma47SplitInducingCoefficient
  (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he

/-- The ambient coordinate of a line of parity `A-1` in the enlarged
split flag. -/
def plateauTrivialLineAxis (e : Fin m ⊕ Sigma I ≃ Fin n) : Fin b ↪ Fin n :=
  ⟨fun a ↦ e (.inr ⟨.inr (.inr a), 0⟩), fun _ _ h ↦ by
    exact Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj (e.injective h))))⟩

include e d hd he in
/-- The compact sign of a retained line is the native diagonal point
with one negative entry at that line's coordinate. -/
theorem plateauTrivialLineSignPoint (a : Fin b) :
    (probe (.inr a)).comp (lemma47SplitCompactComplexRestriction (n := n) w).toAlgHom =
      nativeLineSignPoint (plateauTrivialLineAxis e a) := by
  let q := lemma47NativeDiagonalPoint m (fun _ ↦ 1)
  let p (i : Fin R) := RealPlane.planeOrthogonalDiagonalPoint (1 : ℂˣ)
  let s (i : Fin j ⊕ Fin b) := (lemma47LineSignUnits (.inr a) i : ℂ)
  let hs := lemma47LineSignUnits_square (j := j) (.inr a)
  let Q := productPoint q p s hs
  let f := lemma47SplitCompactComplexRestriction (n := n) w
  let z : Fin n → ℂˣ := fun i ↦ if i = plateauTrivialLineAxis e a then -1 else 1
  change Q.comp f.toAlgHom = lemma47NativeDiagonalPoint n z
  apply toConv_injective
  apply lemma47NativePoint_injective n
  apply Units.ext
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  have h := lemma47SplitCompact_nativePhaseMatrix I e d hd he Q
  have hQ := lemma47SplitCompactProductPoint_data (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he q p s hs
  dsimp only at hQ h
  rw [hQ] at h
  have hzN := (lemma47NativeCompactHopfEquiv_atPoint n (toConv (lemma47NativeDiagonalPoint n z))).symm.trans
    (lemma47NativeDiagonalPoint_matrix n z)
  change ((originalNativeSymplecticMatrixCoordinates n).points (toConv (Q.comp f.toAlgHom))).val.submatrix e e =
    ((originalNativeSymplecticMatrixCoordinates n).points (toConv (lemma47NativeDiagonalPoint n z))).val.submatrix e e
  rw [hzN, h]
  have hres : (lemma47CompactProductPointData q p s hs).val.1.val.toBlocks₁₁ +
      Complex.I • (lemma47CompactProductPointData q p s hs).val.1.val.toBlocks₁₂ = 1 := by
    rw [lemma47CompactProductPointData_residual]
    exact (lemma47NativeCompactPhase_matrix (toConv q)).symm.trans
      ((lemma47NativeCompactHopfEquiv_atPoint m (toConv q)).symm.trans
        ((lemma47NativeDiagonalPoint_matrix m (fun _ ↦ 1)).trans Matrix.diagonal_one))
  have hplanes (i : Fin R) : ((lemma47CompactProductPointData q p s hs).val.2 (.inl i)).val = 1 := by
    rw [lemma47CompactProductPointData_plane]
    have hp : RealPlane.planeOrthogonalGenericMatrix.map (p i) = 1 := by
      rw [show p i = _ from rfl, RealPlane.planeOrthogonalDiagonalPoint_matrix]
      ext x y
      fin_cases x <;> fin_cases y <;> simp [RealPlane.planeOrthogonalDiagonalMatrix]
    rw [hp, mul_one, mul_eq_one_comm.mp RealPlane.planeIsotropicChange_inverse_mul]
  have hline (i : Fin j ⊕ Fin b) := lemma47CompactProductPointData_line q p s hs i
  have hz (i : Fin m ⊕ Sigma I) : (z (e i) : ℂ) = if i = .inr ⟨.inr (.inr a), 0⟩ then -1 else 1 := by
    change (ite (e i = e (.inr ⟨.inr (.inr a), 0⟩)) (-1 : ℂˣ) 1).val = _
    simp only [e.injective.eq_iff]
    split <;> rfl
  rw [hres]
  ext (i | ⟨i, u⟩) (k | ⟨k, v⟩)
  · simp [Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply, hz, e.injective.eq_iff]
  · simp [Matrix.fromBlocks, e.injective.eq_iff]
  · simp [Matrix.fromBlocks, e.injective.eq_iff]
  · by_cases h : i = k
    · subst k
      cases i with
      | inl i =>
        simp [Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply, hplanes, hz, e.injective.eq_iff]
      | inr i =>
        have hu : u = 0 := Subsingleton.elim _ _
        have hv : v = 0 := Subsingleton.elim _ _
        subst u
        subst v
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq, hline,
          Matrix.submatrix_apply, Matrix.diagonal_apply_eq, hz, Sum.inr.injEq, Sigma.mk.inj_iff]
        simp [s, lemma47LineSignUnits] <;> split <;> rfl
    · have hne : (⟨i, u⟩ : Sigma I) ≠ ⟨k, v⟩ := fun heq ↦ h (congrArg Sigma.fst heq)
      simp [Matrix.fromBlocks, Matrix.blockDiagonal'_apply_ne _ u v h, hne, e.injective.eq_iff]

include e d hd he in
/-- Compact equivariance of evaluation gives the prescribed sign on the
enlarged inducing coefficient. -/
theorem plateauTrivialLine_evaluation_sign
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) U)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (φ : U →ₗ[ℂ] (coef (m + 1) k hk H).V)
    (hφ : ∀ (p : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ) u,
      φ (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := n) w).toAlgHom) c u) =
        atPoint p (coef (m + 1) k hk H).coaction (φ u))
    (a : Fin b) (u : U) :
    φ (atPoint (nativeLineSignPoint (plateauTrivialLineAxis e a)) c u) = (-1 : ℂ) ^ m • φ u := by
  rw [← plateauTrivialLineSignPoint e d hd he a, hφ]
  simpa using lemma47SplitInducingCoefficient_line_sign (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he (m + 1) k hk H (.inr a) (φ u)


end ClassicalFPP.SectionFour
