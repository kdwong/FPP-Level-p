import ClassicalFPP.SectionFiveQuaternionicRealification
import ClassicalFPP.SectionFiveQuaternionicMatrixRange
import ClassicalFPP.ComplexPointHom

/-! The real points and defining action of the original compact quaternionic group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix WithConv Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "n" => r + r
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "Idx" => Fin n ⊕ Fin n
local notation "E" => toSymplecticBlocks r ℂ

private def realMatrix (f : K →ₐ[ℝ] ℝ) : Matrix Idx Idx ℝ :=
  (quaternionicCompactGenericMatrix r).map f

private theorem realMatrix_symplectic (f : K →ₐ[ℝ] ℝ) :
    realMatrix r f ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  SymplecticGroup.map_mem (quaternionicCompactGenericMatrix_symplectic r) f

private theorem realMatrix_orthogonal (f : K →ₐ[ℝ] ℝ) :
    (realMatrix r f).transpose * realMatrix r f = 1 := by
  have h := congrArg (fun M : Matrix Idx Idx K ↦ M.map f)
    (quaternionicCompactGenericMatrix_orthogonal r)
  simpa only [realMatrix, Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_one _ (map_zero f) (map_one f)] using h

private theorem realMatrix_commute (f : K →ₐ[ℝ] ℝ) :
    Commute (realMatrix r f) (Matrix.J (Fin n) ℝ) := by
  have h := congrArg (fun X : Matrix Idx Idx ℝ ↦ X * realMatrix r f)
    (SymplecticGroup.mem_iff.mp (realMatrix_symplectic r f))
  change realMatrix r f * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * realMatrix r f
  simpa only [Matrix.mul_assoc, realMatrix_orthogonal, Matrix.mul_one] using h

def quaternionicCompactRealPointMatrix (f : K →ₐ[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (quaternionicCompactUniversal r).val.map (complexPoint K f)

private theorem point_upper (f : K →ₐ[ℝ] ℝ) :
    quaternionicCompactRealPointMatrix r f = complexMatrixOfRealBlocks (realMatrix r f) := by
  have hU : (quaternionicCompactUniversal r).val =
      (scalarSymplecticCayley (quaternionicCompactComplexMatrix r)).toBlocks₁₁ := by
    rw [quaternionicCompactComplexMatrix_inverse, scalarCompactInverseMatrix_cayley]
    rfl
  have hM : (quaternionicCompactComplexMatrix r).map (complexPoint K f) =
      (realMatrix r f).map (algebraMap ℝ ℂ) := by
    ext i j
    change complexPoint K f ((1 : ℂ) ⊗ₜ[ℝ] quaternionicCompactGenericMatrix r i j) = _
    simp only [complexPoint_tmul, one_mul]
    rfl
  unfold quaternionicCompactRealPointMatrix
  rw [hU]
  change ((scalarSymplecticCayley (quaternionicCompactComplexMatrix r)).map
    (complexPoint K f)).toBlocks₁₁ = _
  rw [scalarSymplecticCayley_map, hM]
  exact scalarCayley_real_matrix_upper _ (realMatrix_commute r f)

theorem quaternionicCompactRealPointMatrix_realification (f : K →ₐ[ℝ] ℝ) :
    complexMatrixRealification (quaternionicCompactRealPointMatrix r f) =
      (quaternionicCompactGenericMatrix r).map f := by
  rw [point_upper]
  obtain ⟨X, hX⟩ := exists_realification_of_commute_J _ (realMatrix_commute r f)
  rw [← hX, complexMatrixOfRealBlocks_realification]
  simpa only [realMatrix] using hX

theorem quaternionicCompactRealPointMatrix_unitary (f : K →ₐ[ℝ] ℝ) :
    quaternionicCompactRealPointMatrix r f ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply complexMatrixRealification_injective
  rw [map_mul, complexMatrixRealification_star, map_one,
    quaternionicCompactRealPointMatrix_realification]
  exact realMatrix_orthogonal r f

theorem quaternionicCompactRealPointMatrix_symplectic (f : K →ₐ[ℝ] ℝ) :
    E (quaternionicCompactRealPointMatrix r f) ∈ Matrix.symplecticGroup (Fin r) ℂ := by
  have h := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic r) (complexPoint K f)
  rw [toSymplecticBlocks_map] at h
  exact h

theorem quaternionicCompactRealPointMatrix_image (U : Matrix (Fin n) (Fin n) ℂ) :
    (∃ f : K →ₐ[ℝ] ℝ, quaternionicCompactRealPointMatrix r f = U) ↔
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ E U ∈ Matrix.symplecticGroup (Fin r) ℂ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨quaternionicCompactRealPointMatrix_unitary r f, quaternionicCompactRealPointMatrix_symplectic r f⟩
  · rintro ⟨hU, hS⟩
    let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨U, hU⟩
    have h := unitary_realification_compact u
    let f := quaternionicCompactEval r (complexMatrixRealification U) h.1 h.2
      (unitary_symplectic_realification_extra r u hS)
    refine ⟨f, ?_⟩
    rw [point_upper]
    change complexMatrixOfRealBlocks ((quaternionicCompactGenericMatrix r).map f) = U
    rw [quaternionicCompactEval_matrix]
    exact complexMatrixOfRealBlocks_realification U

theorem quaternionicCompactRealPointMatrix_injective : Function.Injective (quaternionicCompactRealPointMatrix r) := by
  intro f g h
  apply quaternionicCompactCoordinate_ext r
  rw [← quaternionicCompactRealPointMatrix_realification r f,
    ← quaternionicCompactRealPointMatrix_realification r g, h]

private def realPointMatrixHom : WithConv (K →ₐ[ℝ] ℝ) →* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  (E).toMonoidHom.comp ((rationalDefiningPointMatrix (quaternionicCompactDefiningRepresentation r)).comp
    (complexPointHom K))

private theorem realPointMatrixHom_apply (p : WithConv (K →ₐ[ℝ] ℝ)) :
    realPointMatrixHom r p = E (quaternionicCompactRealPointMatrix r p.ofConv) := by
  change E (rationalDefiningPointMatrix (quaternionicCompactDefiningRepresentation r)
    (complexPointHom K p)) = _
  rw [rationalDefiningPointMatrix_eq, quaternionicCompactDefiningRepresentation_coefficients]
  rfl

def quaternionicCompactRealSymplecticHom : WithConv (K →ₐ[ℝ] ℝ) →* Matrix.symplecticGroup (Fin r) ℂ :=
  (realPointMatrixHom r).codRestrict _ (fun p ↦ by
    rw [realPointMatrixHom_apply]
    exact quaternionicCompactRealPointMatrix_symplectic r p.ofConv)

theorem quaternionicCompactRealSymplecticHom_injective : Function.Injective (quaternionicCompactRealSymplecticHom r) := by
  intro p q h
  have hm := congrArg (fun g : Matrix.symplecticGroup (Fin r) ℂ ↦ g.val) h
  change realPointMatrixHom r p = realPointMatrixHom r q at hm
  rw [realPointMatrixHom_apply, realPointMatrixHom_apply] at hm
  apply WithConv.ext
  exact quaternionicCompactRealPointMatrix_injective r ((E).injective hm)

private theorem blocks_unitary_iff (U : Matrix (Fin n) (Fin n) ℂ) :
    E U ∈ Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ ↔ U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have ht : E (star U) = star (E U) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.mem_unitaryGroup_iff', ← ht,
    ← map_mul E, ← map_one E]
  exact (E).injective.eq_iff

theorem quaternionicCompactRealSymplecticHom_range :
    (quaternionicCompactRealSymplecticHom r).range = (endQuaternionSymplecticHom r).range := by
  apply Subgroup.ext
  intro g
  rw [mem_endQuaternionSymplectic_range_iff]
  constructor
  · rintro ⟨p, rfl⟩
    change realPointMatrixHom r p ∈ Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ
    rw [realPointMatrixHom_apply, blocks_unitary_iff]
    exact quaternionicCompactRealPointMatrix_unitary r p.ofConv
  · intro hg
    let U := (E).symm g.val
    have he : E U = g.val := (E).apply_symm_apply _
    have hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ := (blocks_unitary_iff r U).mp (by rw [he]; exact hg)
    have hs : E U ∈ Matrix.symplecticGroup (Fin r) ℂ := by rw [he]; exact g.property
    obtain ⟨f, hf⟩ := (quaternionicCompactRealPointMatrix_image r U).mpr ⟨hu, hs⟩
    refine ⟨toConv f, Subtype.ext ?_⟩
    change realPointMatrixHom r (toConv f) = g.val
    rw [realPointMatrixHom_apply]
    change E (quaternionicCompactRealPointMatrix r f) = g.val
    rw [hf, he]

def quaternionicCompactOriginalRealPointsEquiv : WithConv (K →ₐ[ℝ] ℝ) ≃* endQuaternionUnitaryGroup r :=
  ((MonoidHom.ofInjective (quaternionicCompactRealSymplecticHom_injective r)).trans
    (MulEquiv.subgroupCongr (quaternionicCompactRealSymplecticHom_range r))).trans
      (endQuaternionCompactMatrixEquiv r).symm

theorem quaternionicCompactOriginalRealPointsEquiv_matrix (p : WithConv (K →ₐ[ℝ] ℝ)) :
    endQuaternionMatrix r (quaternionicCompactOriginalRealPointsEquiv r p) =
      E (quaternionicCompactRealPointMatrix r p.ofConv) := by
  let q := MulEquiv.subgroupCongr (quaternionicCompactRealSymplecticHom_range r)
    (MonoidHom.ofInjective (quaternionicCompactRealSymplecticHom_injective r) p)
  have h := congrArg (fun g : (endQuaternionSymplecticHom r).range ↦ g.val.val)
    ((endQuaternionCompactMatrixEquiv r).apply_symm_apply q)
  change endQuaternionMatrix r (quaternionicCompactOriginalRealPointsEquiv r p) = realPointMatrixHom r p at h
  exact h.trans (realPointMatrixHom_apply r p)

theorem quaternionicCompactOriginalRealPointsEquiv_action (p : WithConv (K →ₐ[ℝ] ℝ))
    (z : Fin r ⊕ Fin r → ℂ) :
    (E (quaternionicCompactRealPointMatrix r p.ofConv)).mulVec z =
      endQuaternionCoordinates r
        (endQuaternionComplexDefiningRepresentation (quaternionicCompactOriginalRealPointsEquiv r p, 1)
          ((endQuaternionCoordinates r).symm z)) := by
  rw [← quaternionicCompactOriginalRealPointsEquiv_matrix]
  exact endQuaternionMatrix_mulVec _ z

end ClassicalFPP.SectionFive
