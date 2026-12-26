import ClassicalFPP.SymplecticCutoffCentralizer
import ClassicalFPP.SymplecticReindex
import ClassicalFPP.SectionFourScalarCompactInverse

/-! Assembly of the cutoff centralizer in prescribed symplectic coordinates. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S] [Algebra ℂ S]
  {z n : ℕ} (e : I ≃ Fin z ⊕ Fin n)

def symplecticCutoffUnsignedCoordinates : I → ℝ :=
  fun i ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (e i)

def symplecticCutoffSignedCoordinates : I ⊕ I → ℝ :=
  Sum.elim (symplecticCutoffUnsignedCoordinates e) (fun i ↦ -symplecticCutoffUnsignedCoordinates e i)

def symplecticCutoffAssembly (A : Matrix.symplecticGroup (Fin z) S)
    (g : Matrix.GeneralLinearGroup (Fin n) S) : Matrix.symplecticGroup I S :=
  symplecticReindex e.symm (symplecticDirectSum
    (A, ⟨scalarSymplecticLeviMatrix g, scalarSymplecticLeviMatrix_mem g⟩))

theorem symplecticCutoffReindex_grading :
    symplecticCoordinateReindex e (Matrix.diagonal (fun i : I ⊕ I ↦
      algebraMap ℝ S (symplecticCutoffSignedCoordinates e i))) =
      Matrix.diagonal (fun i ↦ algebraMap ℝ S
        (symplecticCutoffCoordinates (Z := Fin z) (N := Fin n) i)) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
      symplecticCutoffUnsignedCoordinates, symplecticCutoffCoordinates,
      symplecticCutoffSignedCoordinates, Matrix.diagonal_apply, e.symm.injective.eq_iff]

theorem symplecticCutoffAssembly_commutes (A : Matrix.symplecticGroup (Fin z) S)
    (g : Matrix.GeneralLinearGroup (Fin n) S) :
    Commute (symplecticCutoffAssembly e A g).val (Matrix.diagonal (fun i : I ⊕ I ↦
      algebraMap ℝ S (symplecticCutoffSignedCoordinates e i))) := by
  let F := symplecticCoordinateReindex (S := S) e
  let E := SectionFive.quaternionicCompactBlockCoordinatesRing (Fin z) (Fin n) S
  have ha : F (symplecticCutoffAssembly e A g).val =
      E.symm (Matrix.fromBlocks A.val 0 0 (scalarSymplecticLeviMatrix g)) :=
    F.apply_symm_apply _
  have hd : E (Matrix.diagonal (fun i ↦ algebraMap ℝ S
      (symplecticCutoffCoordinates (Z := Fin z) (N := Fin n) i))) =
      Matrix.fromBlocks 0 0 0 (scalarSymplecticBlockGrading (Fin n) S) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [E, SectionFive.quaternionicCompactBlockCoordinatesRing,
        symplecticCutoffCoordinates, scalarSymplecticBlockGrading_eq,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.fromBlocks] <;>
      split_ifs <;> simp_all
  change _ * _ = _ * _
  apply F.injective
  rw [map_mul, map_mul, ha, symplecticCutoffReindex_grading]
  apply E.injective
  rw [map_mul, map_mul, E.apply_symm_apply, hd]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, scalarSymplecticLeviMatrix_commutes]

/-- Every point of the cutoff centralizer is assembled from its zero
symplectic block and its exterior general-linear block. -/
theorem exists_symplecticCutoffAssembly (M : Matrix.symplecticGroup I S)
    (hM : Commute M.val (Matrix.diagonal (fun i : I ⊕ I ↦
      algebraMap ℝ S (symplecticCutoffSignedCoordinates e i)))) :
    ∃ A : Matrix.symplecticGroup (Fin z) S, ∃ g : Matrix.GeneralLinearGroup (Fin n) S,
      symplecticCutoffAssembly e A g = M := by
  let F := symplecticCoordinateReindex (S := S) e
  have hc : Commute (F M.val) (Matrix.diagonal (fun i ↦ algebraMap ℝ S
      (symplecticCutoffCoordinates (Z := Fin z) (N := Fin n) i))) := by
    rw [← symplecticCutoffReindex_grading e]
    exact hM.map F
  obtain ⟨A, g, hg⟩ := symplectic_cutoff_centralizer_decomposition (F M.val)
    ((symplecticCoordinateReindex_mem_iff e M.val).mpr M.property) hc
  refine ⟨A, g, Subtype.ext ?_⟩
  apply F.injective
  change F (F.symm _) = F M.val
  rw [F.apply_symm_apply]
  exact hg.symm

variable {T : Type*} [CommRing T] [Algebra ℂ T]

/-- The assembled matrix respects scalar specialization, with the
prescribed zero symplectic and exterior general-linear factors. -/
theorem symplecticCutoffAssembly_map (f : S →ₐ[ℂ] T)
    (A : Matrix.symplecticGroup (Fin z) S) (g : Matrix.GeneralLinearGroup (Fin n) S)
    (A' : Matrix.symplecticGroup (Fin z) T) (g' : Matrix.GeneralLinearGroup (Fin n) T)
    (hA : A.val.map f = A'.val) (hg : Matrix.GeneralLinearGroup.map f.toRingHom g = g') :
    (symplecticCutoffAssembly e A g).val.map f = (symplecticCutoffAssembly e A' g').val := by
  have hv : g.val.map f = g'.val := congrArg Units.val hg
  have hi : (g⁻¹).val.map f = (g'⁻¹).val := by
    change (Matrix.GeneralLinearGroup.map f.toRingHom (g⁻¹)).val = _
    rw [Matrix.GeneralLinearGroup.map_inv, hg]
  have hL : (scalarSymplecticLeviMatrix g).map f = scalarSymplecticLeviMatrix g' := by
    rw [scalarSymplecticLeviMatrix, Matrix.fromBlocks_map, Matrix.transpose_map, hv, hi]
    simp [scalarSymplecticLeviMatrix]
  let E := SectionFive.quaternionicCompactBlockCoordinatesRing (Fin z) (Fin n) S
  let E' := SectionFive.quaternionicCompactBlockCoordinatesRing (Fin z) (Fin n) T
  have he (C : Matrix ((Fin z ⊕ Fin z) ⊕ (Fin n ⊕ Fin n))
      ((Fin z ⊕ Fin z) ⊕ (Fin n ⊕ Fin n)) S) :
      (symplecticCoordinateReindex e.symm (E.symm C)).map f =
        symplecticCoordinateReindex e.symm (E'.symm (C.map f)) := rfl
  change (symplecticCoordinateReindex e.symm
    (E.symm (Matrix.fromBlocks A.val 0 0 (scalarSymplecticLeviMatrix g)))).map f = _
  rw [he, Matrix.fromBlocks_map, hA, hL]
  simp only [Matrix.map_zero, map_zero]
  rfl

end ClassicalFPP
