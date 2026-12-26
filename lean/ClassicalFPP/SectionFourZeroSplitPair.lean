import ClassicalFPP.SectionFourZeroSplitParabolic
import ClassicalFPP.SectionFourCompactAdjointBracket
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-! The actual finite-sign action on the original minimal real parabolic. -/

noncomputable section
open Matrix LieAlgebra WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "B" => ZeroSignCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Idx" => Fin r ⊕ Fin r
local notation "P" => zeroSignAmbientPair r
local notation "S" => zeroSplitParabolic r

/-- The values of a finite sign point on the two original symplectic blocks. -/
def zeroSignPointDiagonal (p : B →ₐ[ℂ] ℂ) : Idx → ℂ :=
  Sum.elim (fun i ↦ p (zeroSignCoordinate r i)) (fun i ↦ p (zeroSignCoordinate r i))

theorem zeroSignPointDiagonal_square (p : B →ₐ[ℂ] ℂ) (i : Idx) :
    zeroSignPointDiagonal r p i * zeroSignPointDiagonal r p i = 1 := by
  cases i <;> exact (map_mul p _ _).symm.trans
    ((congrArg p (zeroSignCoordinate_mul_self r _)).trans (map_one p))

private theorem signPoint_matrix (p : B →ₐ[ℂ] ℂ) :
    (compactSymplecticDefiningPoints r
      (toConv (p.comp (zeroSignRestriction r).toAlgHom))).val.val =
        Matrix.diagonal (zeroSignPointDiagonal r p) := by
  rw [compactSymplecticDefiningPoints_matrix]
  change ((compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r)).map p = _
  rw [zeroSignRestrictionAlgHom_matrix, zeroSignMatrix_diagonal, Matrix.diagonal_map (map_zero p)]
  congr 1
  funext i
  cases i <;> rfl

/-- The restricted adjoint action is literal conjugation by the original sign matrix. -/
theorem zeroSignAmbient_matrix_atPoint (p : B →ₐ[ℂ] ℂ) (X : g) :
    (symplecticComplexification (atPoint p (P).adjoint X)).val =
      Matrix.diagonal (zeroSignPointDiagonal r p) * (symplecticComplexification X).val *
        Matrix.diagonal (zeroSignPointDiagonal r p) := by
  let q : WithConv (A →ₐ[ℂ] ℂ) := toConv (p.comp (zeroSignRestriction r).toAlgHom)
  let u := compactSymplecticDefiningPoints r q
  have hu : u * u = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change u.val.val * u.val.val = 1
    rw [show u.val.val = Matrix.diagonal (zeroSignPointDiagonal r p) from signPoint_matrix r p,
      Matrix.diagonal_mul_diagonal]
    simpa only [zeroSignPointDiagonal_square] using (Matrix.diagonal_one :
      Matrix.diagonal (1 : Idx → ℂ) = 1)
  have hi : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu
  have hinv : (compactSymplecticDefiningPoints r q⁻¹).val.val =
      Matrix.diagonal (zeroSignPointDiagonal r p) := by
    calc
      _ = (u⁻¹).val.val := congrArg (fun z ↦ z.val.val)
        (map_inv (compactSymplecticDefiningPoints r) q)
      _ = u.val.val := congrArg (fun z ↦ z.val.val) hi
      _ = _ := signPoint_matrix r p
  change (symplecticComplexification (atPoint p
    (corestrictRationalComodule (zeroSignRestriction r).toCoalgHom
      (originalSymplecticCartanPair r).adjoint) X)).val = _
  rw [pairCoordinate_corestrict_atPoint]
  change (symplecticComplexification (atPoint q.ofConv (compactOriginalAdjoint r) X)).val = _
  rw [compactOriginalAdjoint_atPoint, signPoint_matrix r p, hinv]

theorem zeroSplitParabolic_sign_stable (p : B →ₐ[ℂ] ℂ) (X : g) (hX : X ∈ S) :
    atPoint p (P).adjoint X ∈ S := by
  rw [zeroSplitParabolic_mem] at hX ⊢
  intro i j hij
  rw [zeroSignAmbient_matrix_atPoint, Matrix.mul_diagonal, Matrix.diagonal_mul, hX i j hij,
    mul_zero, zero_mul]

/-- The actual minimal real parabolic carries the restricted original finite sign action. -/
def zeroSplitParabolicPair : PairCoordinates B S where
  inclusion := 0
  adjoint :=
    letI := (P).adjoint
    (subcomoduleOfAlgebraicPoints (zeroSign_algebraicPointsSeparate r) (P).adjoint
      (S).toSubmodule (zeroSplitParabolic_sign_stable r)).instComodule

theorem zeroSplitParabolicPair_inclusion :
    (S).incl.comp (zeroSplitParabolicPair r).inclusion = (P).inclusion := by
  apply LieHom.ext
  intro D
  rw [zeroSign_tangent_eq_zero D]
  exact (map_zero (P).inclusion).symm

theorem zeroSplitParabolicPair_adjoint :
    ((S).incl.toLinearMap.rTensor B).comp (zeroSplitParabolicPair r).adjoint.coact =
      (P).adjoint.coact.comp (S).incl.toLinearMap :=
  letI := (P).adjoint
  (subcomoduleOfAlgebraicPoints (zeroSign_algebraicPointsSeparate r) (P).adjoint
    (S).toSubmodule (zeroSplitParabolic_sign_stable r)).subtype.map_coact

end ClassicalFPP.SectionFour
