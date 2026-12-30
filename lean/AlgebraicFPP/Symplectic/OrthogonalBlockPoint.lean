import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Independent compact actions in a product of orthogonal groups. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace ClassicalFPP.CompactMultiplicity

variable {O J : Type} [CommRing O] [Algebra ℝ O]
  {F : J → Type} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]

local notation "B" => ℂ ⊗[ℝ] O
local notation "I" => {j : J // Fintype.card (F j) = 2}
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Every collection of orthogonal transformations of the two-dimensional
blocks lifts to a single complex point, with identity on the remaining
blocks. The displayed submatrices are in the prescribed ordered bases. -/
theorem orthogonal_block_point
    (C : ∀ j, Matrix (F j) (F j) O)
    (hs : ∀ Q : ∀ j, Matrix.orthogonalGroup (F j) ℂ,
      ∃ p : O →ₐ[ℝ] ℂ, ∀ j, (C j).map p = (Q j).val)
    (e : ∀ i : I, Fin 2 ≃ F i.val) (Y : I → M)
    (hY : ∀ i, (Y i).transpose * Y i = 1) :
    ∃ x : B →ₐ[ℂ] ℂ, ∀ i : I,
      ((((C i.val).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)).submatrix
        (e i) (e i)).map x) = Y i := by
  let Q (j : J) : Matrix.orthogonalGroup (F j) ℂ :=
    if hj : Fintype.card (F j) = 2 then
      let i : I := ⟨j, hj⟩
      let r := Matrix.reindexRingEquiv ℂ (e i)
      ⟨r (Y i), (Matrix.mem_orthogonalGroup_iff' _ _).mpr (by
        change r (Y i).transpose * r (Y i) = 1
        rw [← map_mul, hY, map_one])⟩
    else 1
  obtain ⟨p, hp⟩ := hs Q
  let x : B →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) p
    (fun _ _ ↦ Commute.all ..)
  have hx (a : O) : x (Algebra.TensorProduct.includeRight a) = p a := by
    simp [x, Algebra.TensorProduct.includeRight_apply]
  refine ⟨x, fun i ↦ ?_⟩
  have he : (Q i.val).val = (Matrix.reindexRingEquiv ℂ (e i)) (Y i) := by
    simp only [Q, dif_pos i.property]
  have hc := (hp i.val).trans he
  ext a b
  have h := congrArg (fun N : Matrix (F i.val) (F i.val) ℂ ↦ N (e i a) (e i b)) hc
  change p (C i.val (e i a) (e i b)) =
    Y i ((e i).symm (e i a)) ((e i).symm (e i b)) at h
  change x (Algebra.TensorProduct.includeRight (C i.val (e i a) (e i b))) = _
  rw [hx]
  simpa only [Equiv.symm_apply_apply] using h

/-- Change to a fixed isotropic basis on each two-dimensional block.
The complex point then evaluates the conjugated coordinate matrices at
the prescribed matrices in that basis. -/
theorem conjugate_block_point
    (C : ∀ j, Matrix (F j) (F j) O)
    (hs : ∀ Q : ∀ j, Matrix.orthogonalGroup (F j) ℂ,
      ∃ p : O →ₐ[ℝ] ℂ, ∀ j, (C j).map p = (Q j).val)
    (e : ∀ i : I, Fin 2 ≃ F i.val) (U V : M) (hVU : V * U = 1)
    (D : I → Matrix (Fin 2) (Fin 2) B)
    (hD : ∀ i, D i = V.map (algebraMap ℂ B) *
      (((C i.val).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)).submatrix
        (e i) (e i)) * U.map (algebraMap ℂ B))
    (Z : I → M) (hZ : ∀ i, (U * Z i * V).transpose * (U * Z i * V) = 1) :
    ∃ x : B →ₐ[ℂ] ℂ, ∀ i, (D i).map x = Z i := by
  obtain ⟨x, hx⟩ := orthogonal_block_point C hs e (fun i ↦ U * Z i * V) hZ
  have hc (A : M) : (A.map (algebraMap ℂ B)).map x = A :=
    Matrix.ext fun a b ↦ x.commutes (A a b)
  refine ⟨x, fun i ↦ ?_⟩
  rw [hD, Matrix.map_mul, Matrix.map_mul, hc, hc, hx]
  simp only [← Matrix.mul_assoc, hVU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hVU, Matrix.mul_one]

end ClassicalFPP.CompactMultiplicity
