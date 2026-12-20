import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberRealization

/-! The full compact ordinary Levi and its orthogonal split-axis factors. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  (S : Type) [CommRing S] [Algebra ℝ S]

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n
local notation "Fib" => ∀ q : Fin (n - s),
  Matrix {i : Fin n // centralSplitAxis s hs i = q}
    {i : Fin n // centralSplitAxis s hs i = q} S

/-- The point obtained by assembling orthogonal matrices has precisely
the prescribed matrices on every actual split-axis fiber. -/
theorem centralOrdinaryCompactFiberRealizationPoint_fiber
    (F : Fib) (hF : ∀ q, (F q).transpose * F q = 1) (q : Fin (n - s)) :
    centralOriginalOrdinaryCompactPointFiberMatrix s hs S
      (centralOrdinaryCompactFiberRealizationPoint s hs F hF) q = F q := by
  let p := centralOrdinaryCompactFiberRealizationPoint s hs F hF
  let C₀ : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let C₀inv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let C : Matrix Idx Idx S :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ S)
  let Cinv : Matrix Idx Idx S :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S)
  let A := centralOrdinaryCompactFiberAssembly s hs F
  let Y : Matrix Idx Idx S := Matrix.fromBlocks A 0 0 A
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  have hC : C₀.map p = C := by
    ext i j
    exact p.commutes _
  have hCi : C₀inv.map p = Cinv := by
    ext i j
    exact p.commutes _
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ S) = 1
    rw [← Matrix.map_mul]
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ S))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ S) (map_zero _) (map_one _)] using h
  have hframe : (C₀inv * centralOriginalOrdinaryGenericMatrix s hs * C₀).map p = Y := by
    rw [Matrix.map_mul, Matrix.map_mul, hC, hCi]
    rw [centralOrdinaryCompactFiberRealizationPoint_matrix s hs F hF]
    change Cinv * (C * Y * Cinv) * C = Y
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C, hright,
      Matrix.one_mul, Matrix.mul_one]
  have hA : Matrix.reindex e e A = Matrix.blockDiagonal' F := by
    change Matrix.reindex e e
      (Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' F)) = _
    exact (Matrix.reindex e e).apply_symm_apply _
  have h := congrArg (fun Z : Matrix Idx Idx S ↦
    Matrix.blockDiag' (Matrix.reindex e e Z.toBlocks₁₁) q) hframe
  change centralOriginalOrdinaryCompactPointFiberMatrix s hs S p q =
    Matrix.blockDiag' (Matrix.reindex e e A) q at h
  rw [hA, Matrix.blockDiag'_blockDiagonal'] at h
  exact h

/-- All orthogonal factors, including every component, of the actual
compact ordinary Levi. -/
abbrev centralOrdinaryCompactFiberGroups :=
  ∀ q : Fin (n - s), Matrix.orthogonalGroup
    {i : Fin n // centralSplitAxis s hs i = q} S

def centralOrdinaryCompactFiberPoints (p : O →ₐ[ℝ] S) :
    centralOrdinaryCompactFiberGroups s hs S :=
  fun q ↦ ⟨centralOriginalOrdinaryCompactPointFiberMatrix s hs S p q,
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr
      (centralOriginalOrdinaryCompactPointFiberMatrix_orthogonal s hs S p q)⟩

/-- The full compact stabilizer is, on points over every commutative
real algebra, the product of the orthogonal groups of its split-axis
fibers. -/
def centralOrdinaryCompactFiberPointsEquiv :
    (O →ₐ[ℝ] S) ≃ centralOrdinaryCompactFiberGroups s hs S where
  toFun := centralOrdinaryCompactFiberPoints s hs S
  invFun F := centralOrdinaryCompactFiberRealizationPoint s hs
    (fun q ↦ (F q).val)
    (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (F q).property)
  left_inv p := by
    apply centralOriginalOrdinaryCompactPointFibers_injective s hs S
    intro q
    exact centralOrdinaryCompactFiberRealizationPoint_fiber s hs S _ _ q
  right_inv F := by
    funext q
    apply Subtype.ext
    exact centralOrdinaryCompactFiberRealizationPoint_fiber s hs S _ _ q

private theorem centralOrdinaryCompactFiberOriginalMatrix_mul
    (F G : centralOrdinaryCompactFiberGroups s hs S) :
    centralOrdinaryCompactFiberOriginalMatrix s hs (fun q ↦ ((F * G) q).val) =
      centralOrdinaryCompactFiberOriginalMatrix s hs (fun q ↦ (F q).val) *
        centralOrdinaryCompactFiberOriginalMatrix s hs (fun q ↦ (G q).val) := by
  let C : Matrix Idx Idx S :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ S)
  let Cinv : Matrix Idx Idx S :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S)
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  let B := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (G q).val)
  have hAB : centralOrdinaryCompactFiberAssembly s hs
      (fun q ↦ ((F * G) q).val) = A * B := by
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change (Matrix.reindexRingEquiv S e)
      (Matrix.blockDiagonal' (fun q ↦ (F q).val * (G q).val)) =
        (Matrix.reindexRingEquiv S e) (Matrix.blockDiagonal' (fun q ↦ (F q).val)) *
          (Matrix.reindexRingEquiv S e) (Matrix.blockDiagonal' (fun q ↦ (G q).val))
    rw [Matrix.blockDiagonal'_mul, map_mul]
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ S) = 1
    rw [← Matrix.map_mul]
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ S))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ S) (map_zero _) (map_one _)] using h
  change C * Matrix.fromBlocks _ 0 0 _ * Cinv =
    (C * Matrix.fromBlocks A 0 0 A * Cinv) *
      (C * Matrix.fromBlocks B 0 0 B * Cinv)
  rw [hAB]
  calc
    C * Matrix.fromBlocks (A * B) 0 0 (A * B) * Cinv =
        C * (Matrix.fromBlocks A 0 0 A * Matrix.fromBlocks B 0 0 B) * Cinv := by
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add]
    _ = (C * Matrix.fromBlocks A 0 0 A * Cinv) *
        (C * Matrix.fromBlocks B 0 0 B * Cinv) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C,
            hright, Matrix.one_mul]

/-- The full compact ordinary-Levi group is the product of its
orthogonal split-axis factors over every commutative real algebra. -/
def centralOrdinaryCompactFiberPointsMulEquiv :
    WithConv (O →ₐ[ℝ] S) ≃* centralOrdinaryCompactFiberGroups s hs S := by
  let e := (centralOrdinaryCompactFiberPointsEquiv s hs S).symm.trans
    (WithConv.equiv (O →ₐ[ℝ] S)).symm
  let f := centralOriginalOrdinaryCompactGeneralLinearPoints s hs S
  let h (F : centralOrdinaryCompactFiberGroups s hs S) :=
    fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (F q).property
  refine ({ toEquiv := e, map_mul' := ?_ } :
    centralOrdinaryCompactFiberGroups s hs S ≃* WithConv (O →ₐ[ℝ] S)).symm
  intro F G
  apply centralOriginalOrdinaryCompactGeneralLinearPoints_injective s hs S
  change f (e (F * G)) = f (e F * e G)
  conv_rhs => rw [map_mul f]
  apply Units.ext
  apply (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks n S).injective
  rw [Units.val_mul,
    map_mul (Langlands.ClassicalAndExceptionalGroups.toSymplecticBlocks n S),
    centralOriginalOrdinaryCompactGeneralLinearPoints_blocks,
    centralOriginalOrdinaryCompactGeneralLinearPoints_blocks,
    centralOriginalOrdinaryCompactGeneralLinearPoints_blocks]
  change (centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOrdinaryCompactFiberRealizationPoint s hs
        (fun q ↦ ((F * G) q).val) (h (F * G))) =
    (centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOrdinaryCompactFiberRealizationPoint s hs (fun q ↦ (F q).val) (h F)) *
    (centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOrdinaryCompactFiberRealizationPoint s hs (fun q ↦ (G q).val) (h G))
  rw [centralOrdinaryCompactFiberRealizationPoint_matrix,
    centralOrdinaryCompactFiberRealizationPoint_matrix,
    centralOrdinaryCompactFiberRealizationPoint_matrix]
  exact centralOrdinaryCompactFiberOriginalMatrix_mul s hs S F G

theorem centralOrdinaryCompactFiberPointsMulEquiv_matrix
    (p : WithConv (O →ₐ[ℝ] S)) (q : Fin (n - s)) :
    ((centralOrdinaryCompactFiberPointsMulEquiv s hs S p) q).val =
      centralOriginalOrdinaryCompactPointFiberMatrix s hs S p.ofConv q := rfl

/-- The factor coordinates commute with every homomorphism of real
coefficient algebras. -/
theorem centralOrdinaryCompactFiberPoints_natural
    {T : Type} [CommRing T] [Algebra ℝ T]
    (f : S →ₐ[ℝ] T) (p : O →ₐ[ℝ] S) (q : Fin (n - s)) :
    centralOriginalOrdinaryCompactPointFiberMatrix s hs T (f.comp p) q =
      (centralOriginalOrdinaryCompactPointFiberMatrix s hs S p q).map f := rfl

end ClassicalFPP.SectionFour
