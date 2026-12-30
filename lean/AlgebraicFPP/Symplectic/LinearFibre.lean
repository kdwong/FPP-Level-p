import AlgebraicFPP.Symplectic.OrthogonalBlockPoint
import AlgebraicFPP.Symplectic.IntertwiningGK
import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryFactorPoints
import ClassicalFPP.SectionFourSignPlaneMonomialPoint
import ClassicalFPP.SectionFourPlaneCompactPoints

/-! Admissibility of an arbitrary product of discrete planes and sign lines. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.CompactMultiplicity ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open OrdinaryInduction RealPlane
open private planePoint_orthogonal from ClassicalFPP.SectionFourCentralOrdinaryFactorPoints

variable {O g J : Type} [CommRing O] [HopfAlgebra ℝ O]
  [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
  {F : J → Type} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
  {P : GKCoordinates (ℂ ⊗[ℝ] O) g} [P.Presentation]

local notation "B" => ℂ ⊗[ℝ] O
local notation "I" => LinearLeviPlaneIndices F
local notation "M" => planeOrthogonalGenericMatrix

/-- The compact projection onto the two-dimensional blocks is surjective
on complex points in every linear Levi presentation. -/
theorem linearLevi_plane_points (C : LinearLeviCoordinates F P)
    (p : I → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ) :
    ∃ x : B →ₐ[ℂ] ℂ, ∀ i, x.comp (C.compact i).toAlgHom = p i := by
  have hs (Q : ∀ j, Matrix.orthogonalGroup (F j) ℂ) :
      ∃ y : O →ₐ[ℝ] ℂ, ∀ j, (C.matrix j).map y = (Q j).val := by
    obtain ⟨y, rfl⟩ := (C.points ℂ).surjective Q
    exact ⟨y, C.points_matrix ℂ y⟩
  obtain ⟨x, hx⟩ := conjugate_block_point C.matrix hs C.planeIndex
    planeIsotropicChange planeIsotropicChangeInverse planeIsotropicChange_inverse_mul
    (fun i ↦ (M).map (C.compact i)) C.compact_matrix
    (fun i ↦ (M).map (p i)) (fun i ↦ planePoint_orthogonal (p i))
  refine ⟨x, fun i ↦ ?_⟩
  apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
  exact hx i

/-- Each discrete plane contributes a pair of infinite strings separated
by one diagonal point. The common character is nonzero at that point
and hence does not identify two strings. -/
theorem linearLevi_discrete_admissible
    (C : LinearLeviCoordinates F P) (k : I → ℕ) (hk : ∀ i, 0 < k i)
    (χ : GroupLike ℂ B) (hχ : (χ : B) ^ 2 = 1)
    (X : Representations.{0} P)
    (R : DiscretePlaneTensorRealization X k
      (LinearLeviCoordinates.plane F P C) C.compact χ) : X.CompactAdmissible := by
  let z (i j : I) : ℂˣ := if j = i then Units.mk0 2 (by norm_num) else 1
  choose x hx using fun i : I ↦ linearLevi_plane_points C
    (fun j ↦ planeOrthogonalDiagonalPoint (z i j))
  let w (i : I) (u : I → Bool × ℕ) := x i (χ : B) * planeValue (k i) (u i)
  have hw (u v : I → Bool × ℕ) (h : ∀ i, w i u = w i v) : u = v := by
    funext i
    have hne : x i (χ : B) ≠ 0 := by
      intro he
      have ht := congrArg (x i) hχ
      simpa [map_pow, he] using ht
    exact planeValue_injective _ (hk i) (mul_left_cancel₀ hne (h i))
  refine compactAdmissible_of_diagonal_points (X := X) R.basis w hw ?_
  intro i
  let c (j : I) (s : Bool) : ℂ := if s then ↑(z i j) else ↑((z i j)⁻¹)
  have hp (j : I) (a s : Bool) :
      x i (C.compact j ((M) (if a then 0 else 1) (if s then 0 else 1))) =
        if a = s then c j s else 0 := by
    have he (u v : Fin 2) : x i (C.compact j ((M) u v)) =
        ((M).map (planeOrthogonalDiagonalPoint (z i j))) u v :=
      DFunLike.congr_fun (hx i j) ((M) u v)
    rw [he, planeOrthogonalDiagonalPoint_matrix]
    cases a <;> cases s <;> simp [c, planeOrthogonalDiagonalMatrix]
  refine ⟨x i, fun u ↦ ?_⟩
  rw [R.atPoint_basis_of_monomial hk (x i) (fun _ ↦ id) c hp u]
  have hrest (j : I) (hj : j ≠ i) :
      c j (u j).1 ^ (k j + 2 * (u j).2) = 1 := by simp [c, z, hj]
  rw [Finset.prod_eq_single i (fun j _ hj ↦ hrest j hj) (by simp)]
  simp [w, c, z, planeValue]

end ClassicalFPP.SectionFour
