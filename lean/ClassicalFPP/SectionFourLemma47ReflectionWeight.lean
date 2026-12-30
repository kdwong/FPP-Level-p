import ClassicalFPP.SectionFourLemma47PermutedDiagonalWeight
import ClassicalFPP.SectionFourLemma47CompactReflectionProduct
import ClassicalFPP.SectionFourLemma47IsotropicCompactBlocks
import ClassicalFPP.SectionFourLemma47BlockRestriction
import ClassicalFPP.SectionFourLemma47ProductAxes

/-! Permutations of the isotropic axes realized by the compact plane reflections. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.GeneralLinear
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "U" => Fin m ⊕ Sigma I₀
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

private def reflectionPlanePoint (s : Bool) : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ :=
  if s then planeOrthogonalReflectionPoint else planeOrthogonalDiagonalPoint 1

private def reflectionAxisPerm (s : Fin R → Bool) : ∀ i : J₀, Equiv.Perm (I₀ i)
  | .inl i => if s i then Equiv.swap 0 1 else Equiv.refl (Fin 2)
  | .inr _ => Equiv.refl (Fin 1)

/-- The permutation fixing the spectator axes and swapping the
two isotropic axes of each selected plane. -/
def lemma47ReflectionAxes (e : U ≃ Fin n) (s : Fin R → Bool) : Equiv.Perm (Fin n) :=
  ((e.symm.trans (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sigmaCongrRight (reflectionAxisPerm s)))).trans e)

private theorem reflectionPlanePoint_permMatrix (s : Fin R → Bool) (i : Fin R) :
    planeOrthogonalGenericMatrix.map (reflectionPlanePoint (s i)) =
      (reflectionAxisPerm (j := j) (b := b) s (.inl i)).permMatrix ℂ := by
  cases h : s i
  · simp only [reflectionPlanePoint, h, Bool.false_eq_true, if_false, reflectionAxisPerm, Matrix.permMatrix_refl]
    rw [planeOrthogonalDiagonalPoint_matrix]
    ext r t
    fin_cases r <;> fin_cases t <;> simp [planeOrthogonalDiagonalMatrix]
  · simp only [reflectionPlanePoint, h, if_true, reflectionAxisPerm]
    change planeOrthogonalGenericMatrix.map planeOrthogonalReflectionPoint = _
    rw [planeOrthogonalReflectionPoint_matrix]
    ext r t
    fin_cases r <;> fin_cases t <;> simp [planeOrthogonalIsotropicForm, Equiv.Perm.permMatrix]

private theorem reflectionPerm_fromBlocks (e : U ≃ Fin n) (s : Fin R → Bool) :
    ((lemma47ReflectionAxes e s).permMatrix ℂ).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (Matrix.blockDiagonal' fun i : J₀ ↦ (reflectionAxisPerm s i).permMatrix ℂ) := by
  classical
  ext (i | ⟨i, u⟩) (l | ⟨l, v⟩)
  · simp [lemma47ReflectionAxes, Equiv.Perm.permMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
  · simp [lemma47ReflectionAxes, Equiv.Perm.permMatrix, Matrix.submatrix_apply, Matrix.fromBlocks]
  · simp [lemma47ReflectionAxes, Equiv.Perm.permMatrix, Matrix.submatrix_apply, Matrix.fromBlocks]
  · by_cases h : i = l
    · subst l
      simp [lemma47ReflectionAxes, Equiv.Perm.permMatrix, Matrix.submatrix_apply, Matrix.fromBlocks]
    · simp [lemma47ReflectionAxes, Equiv.Perm.permMatrix, Matrix.submatrix_apply, Matrix.fromBlocks,
        Matrix.blockDiagonal'_apply_ne _ _ _ h, h]

/-- The split compact point reflecting precisely the selected planes. -/
def lemma47SplitReflectionPoint
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (s : Fin R → Bool) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
    (lemma47NativeDiagonalPoint m (fun _ ↦ 1)) (fun i ↦ reflectionPlanePoint (s i)) (fun _ ↦ 1) (fun _ ↦ one_pow 2)

private theorem frame_reflection_factor (s : Fin R → Bool) (i : J₀) :
    let a := lemma47CompactProductPointData (lemma47NativeDiagonalPoint m (fun _ ↦ 1))
      (fun i ↦ reflectionPlanePoint (s i)) (fun _ : Fin j ⊕ Fin b ↦ (1 : ℂ)) (fun _ ↦ one_pow 2)
    lemma47CompactFrameBlockInverse i * (a.val.2 i).val * lemma47CompactFrameBlock i =
      (reflectionAxisPerm s i).permMatrix ℂ := by
  dsimp only
  cases i with
  | inl i =>
    rw [lemma47CompactProductPointData_plane, lemma47CompactFrameBlockInverse, lemma47CompactFrameBlock]
    simp only [← Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.mul_one]
    exact reflectionPlanePoint_permMatrix s i
  | inr i =>
    rw [lemma47CompactProductPointData_line, lemma47CompactFrameBlockInverse, lemma47CompactFrameBlock,
      Matrix.one_mul, Matrix.mul_one, reflectionAxisPerm, Matrix.permMatrix_refl, Matrix.diagonal_one]

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "g" => (lemma47CompactIsotropicFrame (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "κ" => (lemma47SplitCompactNativePoint (n := n) (Z := Fin m) (J := J₀) I₀ e d)

include e d hd he in
/-- In the isotropic frame the chosen compact reflections act by the
corresponding permutation matrix. -/
theorem lemma47SplitReflectionPoint_matrix (s : Fin R → Bool) :
    let p := lemma47SplitReflectionPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he s
    ((g)⁻¹).val * (κ (toConv p)).val * (g).val = (lemma47ReflectionAxes e s).permMatrix ℂ := by
  let q := lemma47NativeDiagonalPoint m (fun _ ↦ 1)
  let p := lemma47SplitReflectionPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he s
  let a := lemma47CompactProductPointData q (fun i ↦ reflectionPlanePoint (s i))
    (fun _ : Fin j ⊕ Fin b ↦ (1 : ℂ)) (fun _ ↦ one_pow 2)
  have hA : lemma47SplitCompactBlockPointsEquiv (n := n) (T := ℂ) (Z := Fin m) (J := J₀) I₀ e d hd he p = a :=
    lemma47SplitCompactProductPoint_data (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he q _ _ _
  have hq : ((originalNativeSymplecticMatrixCoordinates m).points (toConv q)).val = 1 := by
    change ((originalNativeSymplecticMatrixCoordinates m).points
      (toConv (lemma47NativeDiagonalPoint m (fun _ ↦ 1)))).val = 1
    rw [lemma47NativeDiagonalPoint_one]
    change (((originalNativeSymplecticMatrixCoordinates m).points) 1).val = 1
    rw [map_one (((originalNativeSymplecticMatrixCoordinates m).points))]
    rfl
  have hres : a.val.1.val.toBlocks₁₁ + Complex.I • a.val.1.val.toBlocks₁₂ = 1 := by
    rw [lemma47CompactProductPointData_residual]
    exact (lemma47NativeCompactPhase_matrix (toConv q)).symm.trans hq
  have hB := lemma47SplitCompact_nativePhaseMatrix I₀ e d hd he p
  dsimp only at hB
  rw [hA, hres] at hB
  have hframe := lemma47CompactIsotropicFrame_on_blockMatrix (n := n) (m := m) (R := R) (j := j) (b := b)
    e (κ (toConv p)).val _ _ hB
  have hblocks := funext (frame_reflection_factor (m := m) (j := j) (b := b) s)
  change ((((g)⁻¹).val * (κ (toConv p)).val * (g).val).submatrix e e) = _ at hframe
  rw [hblocks] at hframe
  exact (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective (hframe.trans (reflectionPerm_fromBlocks e s).symm)

/-- Swapping the two entries of every increasing plane orders each
plane weight. -/
theorem lemma47ReflectionAxes_orders (β : Fin n → ℤ) :
    let rowWeight := lemma47ProductWeight e β
    let s := fun i ↦ decide (rowWeight.upper i < rowWeight.lower i)
    let row := lemma47ProductWeight e (β ∘ lemma47ReflectionAxes e s)
    ∀ i, row.lower i ≤ row.upper i := by
  dsimp only [lemma47ProductWeight]
  intro i
  by_cases h : β (e (.inr ⟨.inl i, 0⟩)) < β (e (.inr ⟨.inl i, 1⟩))
  · simpa [lemma47ReflectionAxes, reflectionAxisPerm, h, Equiv.swap_apply_def] using h.le
  · simpa [lemma47ReflectionAxes, reflectionAxisPerm, h] using le_of_not_gt h

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis I₀ e d)
local notation "ρ" => lemma47SplitCompactComplexRestriction (lemma47SplitAxis I₀ e d)
local notation "A" => ℂ ⊗[ℝ] A₀

include e d hd he in
/-- If a compact intertwiner detects a weight in the isotropic frame,
it also detects the weight obtained by ordering all the planes. -/
theorem lemma47Reflect_detected_weight {V E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] (c : RationalRepresentation A₀ V) (Z : TauCeti.Comodule ℂ B E)
    (β : Fin n → ℤ) (v : V) (hv : ∀ i,
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (f : V →ₗ[ℂ] E) (hf : ∀ (p : B →ₐ[ℂ] ℂ) x, f (atPoint (p.comp (ρ).toAlgHom) c x) = atPoint p Z (f x))
    (h : f (atPoint (lemma47NativePointOfMatrix n (g)).ofConv c v) ≠ 0) :
    ∃ (γ : Fin n → ℤ) (u : V),
      (∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) u = (γ i : ℂ) • u) ∧
      f (atPoint (lemma47NativePointOfMatrix n (g)).ofConv c u) ≠ 0 ∧
      ∀ i, (lemma47ProductWeight e γ).lower i ≤ (lemma47ProductWeight e γ).upper i := by
  let row := lemma47ProductWeight e β
  let s := fun i ↦ decide (row.upper i < row.lower i)
  let σ := lemma47ReflectionAxes e s
  let p := lemma47SplitReflectionPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he s
  let r : WithConv (A →ₐ[ℂ] ℂ) := toConv (p.comp (ρ).toAlgHom)
  let a := lemma47NativePointOfMatrix n (g)
  let q := a⁻¹ * r * a
  let u := atPoint q.ofConv c v
  have ha : (originalNativeSymplecticMatrixCoordinates n).points a = (g) :=
    lemma47NativePointOfMatrix_apply n (g)
  let N := (originalNativeSymplecticMatrixCoordinates n).points
  have hmat : (N q).val = σ.permMatrix ℂ := by
    change (N (a⁻¹ * r * a)).val = _
    rw [map_mul N, map_mul N, map_inv N a, ha]
    exact lemma47SplitReflectionPoint_matrix e d hd he s
  refine ⟨β ∘ σ, u, lemma47OriginalDiagonalWeight_perm n c β v hv q σ hmat, ?_,
    lemma47ReflectionAxes_orders e β⟩
  have ha' : a * q = r * a := by
    change a * (a⁻¹ * r * a) = r * a
    have h1 : a * a⁻¹ = 1 := mul_inv_cancel a
    have hr : (1 : WithConv (A →ₐ[ℂ] ℂ)) * r = r := one_mul r
    rw [← mul_assoc a (a⁻¹ * r) a, ← mul_assoc a a⁻¹ r, h1, hr]
  change f (atPoint a.ofConv c (atPoint q.ofConv c v)) ≠ 0
  rw [← atPoint_convMul, ha', atPoint_convMul]
  change f (atPoint (p.comp (ρ).toAlgHom) c (atPoint a.ofConv c v)) ≠ 0
  rw [hf p]
  intro hzero
  let t : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  have heq := congrArg (atPoint (t⁻¹).ofConv Z) hzero
  change atPoint (t⁻¹).ofConv Z (atPoint t.ofConv Z (f (atPoint a.ofConv c v))) = _ at heq
  have h1 : t⁻¹ * t = 1 := inv_mul_cancel t
  rw [← atPoint_convMul, h1, atPoint_convOne, map_zero] at heq
  exact h heq

end ClassicalFPP.SectionFour
