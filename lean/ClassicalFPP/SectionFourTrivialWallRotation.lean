import ClassicalFPP.SectionFourTrivialWallWeylWeights
import ClassicalFPP.SectionFourCompactMatrixCovariance
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Bounds for the infinitesimal compact rotation of a contributing block. -/

noncomputable section

open Matrix LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An elementary frame in which the real two-coordinate rotation is diagonal. -/
private def rotationDiagonalFrame (i j : I) (hij : i ≠ j) :
    Matrix.GeneralLinearGroup I ℂ :=
  let unit (a b : I) (h : a ≠ b) (z : ℂ) : Matrix.GeneralLinearGroup I ℂ :=
    ⟨Matrix.transvection a b z, Matrix.transvection a b (-z),
      by
        exact (Matrix.transvection_mul_transvection_same (i := a) (j := b) h z (-z)).trans (by simp),
      by
        exact (Matrix.transvection_mul_transvection_same (i := a) (j := b) h (-z) z).trans (by simp)⟩
  unit j i hij.symm (-Complex.I) * unit i j hij (-Complex.I / 2)

/-- The two-coordinate rotation is conjugate to the diagonal generator
multiplied by the imaginary unit. -/
private theorem rotationDiagonalFrame_mul (i j : I) (hij : i ≠ j) :
    let g := rotationDiagonalFrame i j hij
    (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) * g.val =
      Complex.I • (g.val * (Matrix.single i i 1 - Matrix.single j j 1)) := by
  intro g
  change (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) *
      (Matrix.transvection j i (-Complex.I) * Matrix.transvection i j (-Complex.I / 2)) = _
  change _ = Complex.I •
      ((Matrix.transvection j i (-Complex.I) * Matrix.transvection i j (-Complex.I / 2)) *
        (Matrix.single i i (1 : ℂ) - Matrix.single j j 1))
  simp [Matrix.transvection, mul_add, add_mul, mul_sub, sub_mul, hij, hij.symm]
  ext a b
  by_cases hai : i = a <;> by_cases haj : j = a <;>
    by_cases hbi : i = b <;> by_cases hbj : j = b <;>
      simp [Matrix.single_apply, hai, haj, hbi, hbj] <;>
      split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- When the two coordinates belong to one block, the rotation generator
is conjugate to the imaginary diagonal generator by a complex point of
that same block group. -/
theorem exists_matrixBlockPoint_rotation_conjugation
    {r : ℕ} {J : Type} [Fintype J] [DecidableEq J] (label : Fin r → J)
    (i j : Fin r) (hne : i ≠ j) (hij : label i = label j) :
    ∃ k : matrixBlockPoints (n := r) (J := J) label,
      let g := matrixBlockPointsEmbedding (n := r) (J := J) label k
      (g⁻¹).val * (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) * g.val =
        Complex.I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) := by
  let g := rotationDiagonalFrame i j hne
  have hs (a b : Fin r) (hab : label a = label b) (z w : ℂ) :
      Matrix.transvection b a z * Matrix.transvection a b w ∈ matrixBlockLie label := by
    have hOne : (1 : Matrix (Fin r) (Fin r) ℂ) ∈ matrixBlockLie label := by
      intro k l hkl
      exact Matrix.one_apply_ne (fun h ↦ hkl (congrArg label h))
    have hSingle (k l : Fin r) (hkl : label k = label l) (x : ℂ) :
        Matrix.single k l x ∈ matrixBlockLie label :=
      matrixSupportedLie_single (fun k l ↦ label k = label l) (by
        intro x y z h₁ h₂
        exact h₁.trans h₂) k l hkl x
    simp only [Matrix.transvection, add_mul, mul_add, mul_one, one_mul, Matrix.single_mul_single_same]
    exact add_mem (add_mem hOne (hSingle b a hab.symm z))
      (add_mem (hSingle a b hab w) (hSingle b b rfl (z * w)))
  have hg : g.val ∈ matrixBlockLie label := hs i j hij (-Complex.I) (-Complex.I / 2)
  have hgi : (g⁻¹).val ∈ matrixBlockLie label := hs j i hij.symm (-(-Complex.I / 2)) (-(-Complex.I))
  obtain ⟨k, hk⟩ := matrixBlockPointsEmbedding_of_supported (n := r) (J := J) label g hg hgi
  refine ⟨k, ?_⟩
  dsimp only
  rw [hk]
  have hd := rotationDiagonalFrame_mul i j hne
  rw [mul_assoc, hd, Matrix.mul_smul, ← mul_assoc, g.inv_mul, one_mul]


section RotationEigenvector

open WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  [AddCommGroup V] [Module ℂ V]

private local instance : LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp

/-- Translating a rotation eigenvector by a point of its own complex block
produces an eigenvector of the corresponding diagonal generator. -/
theorem exists_matrixBlockPoint_diagonal_eigenvector_of_rotation
    (label : Fin r → J) (c : RationalRepresentation (compactSymplecticCoordinateAlgebra r) V)
    (S : Subrepresentation (matrixBlockPointRepresentation label c))
    (i j : Fin r) (hne : i ≠ j) (hij : label i = label j)
    (s : ℂ) (v : V) (hvS : v ∈ S.toSubmodule) (hv : v ≠ 0)
    (hvR : originalCompactMatrixAction r c (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) v = s • v) :
    ∃ z ∈ S.toSubmodule, z ≠ 0 ∧
      originalCompactMatrixAction r c (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) z =
        (s / Complex.I) • z := by
  obtain ⟨k, hk⟩ := exists_matrixBlockPoint_rotation_conjugation label i j hne hij
  let g := matrixBlockPointsEmbedding label k
  let ρ := matrixBlockPointRepresentation label c
  let z := ρ k⁻¹ v
  have hzS : z ∈ S.toSubmodule := S.apply_mem_toSubmodule k⁻¹ hvS
  have hz : z ≠ 0 := by
    intro hz
    have h : ρ k z = v := by
      change ρ k (ρ k⁻¹ v) = v
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact hv (h.symm.trans (hz ▸ map_zero (ρ k)))
  let R := Matrix.single j i (1 : ℂ) - Matrix.single i j 1
  let D := Matrix.single i i (1 : ℂ) - Matrix.single j j 1
  change (g⁻¹).val * R * g.val = Complex.I • D at hk
  let q := lemma47NativePointOfMatrix r g⁻¹
  have hzq : z = atPoint q.ofConv c v := by
    change atPoint (lemma47NativePointOfMatrix r (matrixBlockPointsEmbedding label k⁻¹)).ofConv c v = _
    rw [map_inv]
  have he := originalCompactMatrixAction_conjugate_atPoint r c g⁻¹ R v
  change originalCompactMatrixAction r c ((g⁻¹).val * R * ((g⁻¹)⁻¹).val) (atPoint q.ofConv c v) =
    atPoint q.ofConv c (originalCompactMatrixAction r c R v) at he
  change originalCompactMatrixAction r c R v = s • v at hvR
  rw [inv_inv, hk, hvR, map_smul, map_smul] at he
  have he' : Complex.I • originalCompactMatrixAction r c D z = s • z := by
    simpa only [LinearMap.smul_apply, ← hzq] using he
  refine ⟨z, hzS, hz, ?_⟩
  calc
    _ = Complex.I⁻¹ • (Complex.I • originalCompactMatrixAction r c D z) :=
      (inv_smul_smul₀ Complex.I_ne_zero _).symm
    _ = _ := by rw [he', smul_smul, mul_comm Complex.I⁻¹ s, ← div_eq_mul_inv]

end RotationEigenvector

section CompactPoints

open LieAlgebra LieModule WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {r : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "I₀" => Fin (r + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "H₀" => matrixDiagonalLie (r + 1)
local notation "Q" β => (matrixRowWeight (r + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H₀ → ℂ)

private local instance (k : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin k) ℝ) := isKilling_sp

local notation "Vec" τ => (Fin (τ).dim → ℂ)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieRingModule (Matrix I₀ I₀ ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieModule ℂ (Matrix I₀ I₀ ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

variable (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
local notation "U" => Vec τ
local notation "c" => τ.action
local notation "ρB" label => (matrixBlockPointRepresentation (n := r + 1) (J := G) label (V := U) c)

/-- An eigenvalue of the infinitesimal rotation in the first and last
coordinates of a compact block has norm at most the highest-weight
spread of the block. -/
theorem matrixBlockPointSubrepresentation_rotation_generator_norm_le
    (label : I₀ → G) (ord : I₀ → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (ρB label)) (hS : IsAtom S)
    (μ : I₀ → ℤ) (u : U) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0) (hμ : u ∈ weightSpace U (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (hspan : (⨆ β : I₀ → ℤ, weightSpace U (Q β)) = ⊤)
    (i j : I₀) (hne : i ≠ j) (hij : label i = label j)
    (hi : ∀ a, label a = label i → ord i ≤ ord a)
    (hj : ∀ a, label a = label j → ord a ≤ ord j)
    (s : ℂ) (v : U) (hvS : v ∈ S.toSubmodule) (hv : v ≠ 0)
    (hvR : ⁅Matrix.single j i (1 : ℂ) - Matrix.single i j 1, v⁆ = s • v) :
    ‖s‖ ≤ ((μ i - μ j : ℤ) : ℝ) := by
  obtain ⟨z, hzS, hz, hzD⟩ := exists_matrixBlockPoint_diagonal_eigenvector_of_rotation
    label c S i j hne hij s v hvS hv hvR
  calc
    ‖s‖ = ‖s / Complex.I‖ := by rw [norm_div, Complex.norm_I, div_one]
    _ ≤ _ := matrixBlockPointSubrepresentation_diagonal_generator_norm_le τ label ord hord S hS
      μ u hu hu0 hμ hupper hspan i j hij hi hj (s / Complex.I) z hzS hz hzD


end CompactPoints

end ClassicalFPP.SectionFour

