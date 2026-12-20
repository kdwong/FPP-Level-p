import ClassicalFPP.SectionFourSignPieriGraded
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exterior coordinates and the split-axis support of their minors. -/

noncomputable section

open Matrix Module Set.powersetCard

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionFour

/-- A coordinate of the exterior action is the minor of the original
matrix with the indicated row and column sets. -/
theorem exteriorPower_coordinate_map
    {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (B : Basis I ℂ V) (f : V →ₗ[ℂ] V)
    (S T : Set.powersetCard I k) :
    (B.exteriorPower k).coord S (exteriorPower.map k f (B.exteriorPower k T)) =
      (Matrix.of (fun i j : Fin k ↦ B.coord (ofFinEmbEquiv.symm S i)
        (f (B (ofFinEmbEquiv.symm T j))))).det := by
  rw [exteriorPower.basis_coord, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  rfl

/-- If matrix entries vanish between different fibres, any nonzero
square minor uses equally many rows and columns in each fibre. -/
theorem det_ne_zero_implies_equal_fibre_card
    {I R : Type*} [DecidableEq I] [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (a b : Fin k → I)
    (hM : ∀ i j, a i ≠ b j → M i j = 0) (hdet : M.det ≠ 0) (q : I) :
    (Finset.univ.filter fun i ↦ a i = q).card = (Finset.univ.filter fun j ↦ b j = q).card := by
  classical
  rw [Matrix.det_apply] at hdet
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have ha (j : Fin k) : a (p j) = b j := by
    by_contra hj
    apply hp
    have hzero : (∏ i, M (p i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i ↦ M (p i) i) (Finset.mem_univ j) (hM (p j) j hj)
    rw [hzero, smul_zero]
  let e : {i : Fin k // a i = q} ≃ {j : Fin k // b j = q} :=
    { toFun := fun i ↦ ⟨p.symm i.val, (ha (p.symm i.val)).symm.trans (by simpa using i.prop)⟩
      invFun := fun j ↦ ⟨p j.val, (ha j.val).trans j.prop⟩
      left_inv := fun i ↦ Subtype.ext (p.apply_symm_apply i.val)
      right_inv := fun j ↦ Subtype.ext (p.symm_apply_apply j.val) }
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

/-- On an exterior power of a fibre-preserving defining action, a
nonzero coordinate preserves the number of chosen axes in each fibre. -/
theorem exteriorPower_coordinate_ne_zero_implies_equal_fibre_card
    {I J V : Type*} [LinearOrder I] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (B : Basis I ℂ V) (f : V →ₗ[ℂ] V) (p : I → J)
    (h : ∀ i j, p i ≠ p j → B.coord i (f (B j)) = 0)
    (S T : Set.powersetCard I k)
    (hne : (B.exteriorPower k).coord S (exteriorPower.map k f (B.exteriorPower k T)) ≠ 0)
    (q : J) :
    (Finset.univ.filter fun i ↦ p (ofFinEmbEquiv.symm S i) = q).card =
      (Finset.univ.filter fun j ↦ p (ofFinEmbEquiv.symm T j) = q).card := by
  let a (i : Fin k) := p (ofFinEmbEquiv.symm S i)
  let b (j : Fin k) := p (ofFinEmbEquiv.symm T j)
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of
    (fun i j ↦ B.coord (ofFinEmbEquiv.symm S i) (f (B (ofFinEmbEquiv.symm T j))))
  have hM (i j : Fin k) (hij : a i ≠ b j) : M i j = 0 :=
    h (ofFinEmbEquiv.symm S i) (ofFinEmbEquiv.symm T j) hij
  have hdet : M.det ≠ 0 := (exteriorPower_coordinate_map B f S T).symm.trans_ne hne
  exact @det_ne_zero_implies_equal_fibre_card J ℂ inferInstance inferInstance k M a b hM hdet q

end ClassicalFPP.SectionFour
