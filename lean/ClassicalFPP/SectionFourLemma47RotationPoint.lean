import ClassicalFPP.SectionFourLemma47LowestCharacter
import ClassicalFPP.SectionFourLemma47DiagonalProductPoint
import ClassicalFPP.SectionFourLemma47NativeBlockCoordinate
import ClassicalFPP.SectionFourLemma47ProductPointAction

/-! Evaluation on the rotation, sign, and residual factors. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "D" => Lemma47CompactRotationProduct R j b m
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] A₀
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "F" => (lemma47SplitCompactReflectionEquiv (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "G" => (lemma47CompactIsotropicFrame (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "Q" => (lemma47SplitCompactProductPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

/-- The inclusion of the rotation and spectator factors into the
actual compact inducing group of complex points. -/
def lemma47SplitRotationPoint : D →* WithConv (B →ₐ[ℂ] ℂ) :=
  (F).toMonoidHom.comp SemidirectProduct.inl

local notation "p" => (lemma47SplitRotationPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
/-- The evaluation attached to a rotation point has the indicated
residual, plane, and sign coordinates. -/
theorem lemma47SplitRotationPoint_apply (x : D) :
    (p x).ofConv = Q x.2.2.ofConv (fun i ↦ planeOrthogonalDiagonalPoint (lemma47RotationParameter x i))
      (fun i ↦ (lemma47RotationSign x i : ℂ)) (lemma47RotationSign_square x) := by
  let y : Lemma47CompactFactorPoints R j b m :=
    (fun i ↦ (x.1 i).val, x.2)
  have hF : lemma47CompactFactorSemidirectEquiv R j b m
      (SemidirectProduct.inl (φ := lemma47CompactReflectionAction R j b m) x) = y := by
    apply Prod.ext
    · funext i
      change planeComplexSemidirectEquiv ⟨x.1 i, 1⟩ = (x.1 i).val
      rw [planeComplexSemidirectEquiv_apply]
      exact mul_one _
    · rfl
  have hdg (i : Fin R) : (y.1 i).ofConv = planeOrthogonalDiagonalPoint (lemma47RotationParameter x i) :=
    congrArg (fun a : planeComplexRotations ↦ a.val.ofConv)
      (planeComplexDiagonalEquiv.apply_symm_apply (x.1 i)).symm
  change ((lemma47SplitCompactPointProductEquiv (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he).symm (lemma47CompactFactorSemidirectEquiv R j b m
      (SemidirectProduct.inl (φ := lemma47CompactReflectionAction R j b m) x))).ofConv = _
  rw [hF, lemma47SplitCompactPointProductEquiv_symm_apply]
  change Q x.2.2.ofConv (fun i ↦ (y.1 i).ofConv) _ _ = _
  rw [funext hdg]

include e d hd he in
theorem lemma47SplitRotationPoint_noResidual (x : D) :
    (p (x.1, (x.2.1, 1))).ofConv =
      lemma47SplitDiagonalProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
        (fun _ ↦ 1) (lemma47RotationParameter x) (lemma47RotationSign x) (lemma47RotationSign_square x) := by
  rw [lemma47SplitRotationPoint_apply]
  exact congrArg (fun q ↦ Q q (fun i ↦ planeOrthogonalDiagonalPoint (lemma47RotationParameter x i))
    (fun i ↦ (lemma47RotationSign x i : ℂ)) (lemma47RotationSign_square x))
    (lemma47NativeDiagonalPoint_one m).symm

include e d hd he in
/-- A residual point acts on the ambient space by its original native
matrix and fixes the complementary axes. -/
theorem lemma47SplitRotationPoint_residual (q : WithConv ((ℂ ⊗[ℝ]
    compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
    toConv ((p ((1 : Fin R → planeComplexRotations), (1, q))).ofConv.comp (r).toAlgHom) =
      toConv (q.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom) := by
  let f := Q q.ofConv (fun _ ↦ planeOrthogonalDiagonalPoint 1) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
  have hpf : (p ((1 : Fin R → planeComplexRotations), (1, q))).ofConv = f := by
    rw [lemma47SplitRotationPoint_apply]
    have hx (i : Fin R) : lemma47RotationParameter
        (((1 : Fin R → planeComplexRotations), (1, q)) : D) i = 1 := map_one _
    unfold f
    congr 1
    exact funext (fun i ↦ congrArg planeOrthogonalDiagonalPoint (hx i))
  rw [hpf]
  apply lemma47NativePoint_injective n
  apply Units.ext
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  change (N (toConv (f.comp (r).toAlgHom))).val.submatrix e e =
    (N (toConv (q.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom))).val.submatrix e e
  let a := lemma47CompactProductPointData q.ofConv (fun _ : Fin R ↦ planeOrthogonalDiagonalPoint 1)
    (fun _ : Fin j ⊕ Fin b ↦ 1) (fun _ ↦ one_pow 2)
  have hf := lemma47SplitCompact_nativePhaseMatrix I₀ e d hd he f
  dsimp only at hf
  rw [show lemma47SplitCompactBlockPointsEquiv I₀ e d hd he f = a from
    lemma47SplitCompactProductPoint_data (n := n) (m := m) (R := R) (j := j) (b := b)
      e d hd he q.ofConv _ _ _] at hf
  have hres : a.val.1.val.toBlocks₁₁ + Complex.I • a.val.1.val.toBlocks₁₂ =
      ((originalNativeSymplecticMatrixCoordinates m).points q).val := by
    rw [lemma47CompactProductPointData_residual]
    exact (lemma47NativeCompactPhase_matrix q).symm
  have hrest : (fun i : J₀ ↦ (a.val.2 i).val) = 1 := by
    funext i
    cases i with
    | inl i =>
      rw [lemma47CompactProductPointData_plane, planeOrthogonalDiagonalPoint_matrix]
      have h : (!![(1 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        ext u v
        fin_cases u <;> fin_cases v <;> simp [Matrix.one_apply]
      simp only [planeOrthogonalDiagonalMatrix, inv_one, Units.val_one, h, Matrix.mul_one]
      exact mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    | inr i =>
      rw [lemma47CompactProductPointData_line]
      ext u v
      fin_cases u
      fin_cases v
      simp [Matrix.one_apply]
  rw [hres, hrest, Matrix.blockDiagonal'_one] at hf
  exact hf.trans (lemma47NativeBlockCoordinate_atPoint e q).symm

local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
theorem lemma47RotationPoint_plane (x : D) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (i : Fin R) (v : planeDiscreteCarrier) :
    atPoint (p x).ofConv (plane k hk i).coaction v =
      atPoint (planeOrthogonalDiagonalPoint (lemma47RotationParameter x i))
        (planeDiscreteRationalCompact (k i) (hk i)) v := by
  rw [lemma47SplitRotationPoint_apply]
  exact lemma47InducingPlane_atProductPoint e d hd he x.2.2.ofConv _ _ _ k hk i v

include e d hd he in
theorem lemma47RotationPoint_line (x : D) (A : ℕ) (i : Fin j ⊕ Fin b) (v : ℂ) :
    atPoint (p x).ofConv (line A i).coaction v =
      ((lemma47RotationSign x i : ℂ) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i) • v := by
  rw [lemma47SplitRotationPoint_apply]
  exact lemma47InducingLine_atProductPoint e d hd he x.2.2.ofConv _ _ _ A i v

include e d hd he in
theorem lemma47RotationPoint_residual (x : D)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (v : H.V) :
    atPoint (p x).ofConv (lemma47SplitResidualModule I₀ e d hd he (Equiv.refl (Fin m)) H).coaction v =
      atPoint x.2.2.ofConv H.coaction v := by
  rw [lemma47SplitRotationPoint_apply]
  exact lemma47InducingResidual_atProductPoint e d hd he x.2.2.ofConv _ _ _ H v

end ClassicalFPP.SectionFour
