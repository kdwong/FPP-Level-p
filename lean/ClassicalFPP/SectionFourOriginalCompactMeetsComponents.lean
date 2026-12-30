import ClassicalFPP.SectionFourOriginalCompactSchemeInclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar

/-! Every ambient real component meets the original compact group. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology

variable (n : ℕ)
local notation "pt" => specOver ℝ ℝ
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "K" => originalSymplecticCompactScheme n
local notation "Gᵣ" => (pt ⟶ (SpG).X)
local notation "Kᵣ" => (pt ⟶ (K).X)
local notation "Sp" => Matrix.symplecticGroup (Fin n) ℝ
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "ιSp" => bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
local notation "SpIdeal" => bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n)

private def symplecticInverseTranspose : MulAut Sp := by
  let T (x : Sp) : Sp := ⟨x.val.transpose, SymplecticGroup.transpose_mem x.property⟩
  have hmul (x y : Sp) : T (x * y) = T y * T x := Subtype.ext (Matrix.transpose_mul _ _)
  have hone : T 1 = 1 := Subtype.ext Matrix.transpose_one
  have hinv (x : Sp) : T x⁻¹ = (T x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, mul_inv_cancel, hone]
  have hself (x : Sp) : T (T x) = x := Subtype.ext (Matrix.transpose_transpose _)
  have h (x : Sp) : T ((T x⁻¹)⁻¹) = x := by rw [← hinv, inv_inv, hself]
  exact
    { toFun := fun x ↦ T x⁻¹
      invFun := fun x ↦ T x⁻¹
      left_inv := h
      right_inv := h
      map_mul' := fun x y ↦ by rw [_root_.mul_inv_rev, hmul] }

/-- The original real Cartan involution is inverse transpose in the
defining symplectic representation. -/
def originalSymplecticRealCartanInvolution : MulAut Gᵣ :=
  (E).trans ((symplecticInverseTranspose n).trans (E).symm)

theorem originalSymplecticRealCartanInvolution_inv_matrix (z : Gᵣ) :
    (E ((originalSymplecticRealCartanInvolution n z)⁻¹)).val = (E z).val.transpose := by
  let θ := originalSymplecticRealCartanInvolution n
  rw [← map_inv θ]
  change (E ((E).symm (symplecticInverseTranspose n (E z⁻¹)))).val = _
  rw [MulEquiv.apply_symm_apply, map_inv]
  change ((((E z)⁻¹)⁻¹ : Sp).val).transpose = _
  rw [inv_inv]

local notation "θ" => originalSymplecticRealCartanInvolution n
local notation "R" => generalLinearRealPointHom (SpG).X.left (n + n) (ιSp)
local notation "M" => Matrix (Fin (n + n)) (Fin (n + n)) ℝ

private theorem definingMatrix_cartanInverse (x : Gᵣ) :
    (R (θ x)⁻¹ : M) = star (R x : M) := by
  apply Matrix.ext
  intro a b
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective b
  have h := congrArg (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ A i j)
    (originalSymplecticRealCartanInvolution_inv_matrix n x)
  exact (symplecticDefiningPoint_entry (θ x)⁻¹ i j).trans
    (h.trans (symplecticDefiningPoint_entry x j i).symm)

private theorem compact_point_of_cartan_fixed (x : Gᵣ) (hfix : θ x = x) :
    ∃ k : Kᵣ, realGroupHom (originalSymplecticCompactInclusion n) k = x := by
  apply (originalSymplecticCompactInclusion_range_iff n x).mpr
  have ht := originalSymplecticRealCartanInvolution_inv_matrix n x
  rw [hfix, map_inv] at ht
  exact (congrArg (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
    A * (E x).val) ht.symm).trans (congrArg Subtype.val (inv_mul_cancel (E x)))

/-- Every connected component of the real symplectic group contains the
image of an original real compact point. -/
theorem originalSymplecticCompactInclusion_meets_components (z : Gᵣ) :
    ∃ k : Kᵣ, realGroupHom (originalSymplecticCompactInclusion n) k ∈ connectedComponent z := by
  let hA : IsAffine (SpG).X.left :=
    TauCeti.CommHopfAlgCat.isAffine_quotientSpec (GeneralLinear.coordinateHopfAlgebra ℝ (n + n)) SpIdeal
  let hι : IsClosedImmersion (ιSp).hom.hom.left :=
    TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι
      (GeneralLinear.coordinateHopfAlgebra ℝ (n + n)) SpIdeal
  have hmeet : ∀ x : Gᵣ, ∃ k : cartanFixedSubgroup θ, (k : Gᵣ) ∈ connectedComponent x :=
    (@cartanFixedSubgroup_connectedComponent_of_algebraic_matrix
      (n + n) (SpG) hA (ιSp) hι θ (definingMatrix_cartanInverse n)).1
  obtain ⟨k, hk⟩ := hmeet z
  obtain ⟨p, hp⟩ :=
    compact_point_of_cartan_fixed n k.val ((mem_cartanFixedSubgroup θ _).mp k.property)
  exact ⟨p, by rw [hp]; exact hk⟩

end ClassicalFPP.SectionFour
