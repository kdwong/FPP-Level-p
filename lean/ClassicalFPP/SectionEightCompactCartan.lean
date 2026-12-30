import ClassicalFPP.SectionEightCoordinates
import ClassicalFPP.PrescribedAdaptedPositiveCartan

/-! For the quaternionic orthogonal pair the compact Cartan is a Cartan
subalgebra of the full complex Lie algebra. We choose a full chamber adapted
to the shifted sites, including equal absolute values and zero sites. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g

abbrev diagonalCartan (D : CompactWeightData P) : LieSubalgebra ℂ (𝔤) :=
  (P.k.incl.comp D.h.incl).range

def diagonalEquiv (D : CompactWeightData P) : D.h ≃ₗ⁅ℂ⁆ diagonalCartan D :=
  LieEquiv.ofInjective (P.k.incl.comp D.h.incl)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

namespace StarCoordinates
variable (C : StarCoordinates D n)

/-- The commutator with the scalar diagonal detects the two off-diagonal
blocks of a matrix in the full Lie algebra. -/
theorem compact_of_scalar_bracket (X : 𝔤)
    (h : ⁅(C.coords.symm (fun _ ↦ (1:ℂ))).val.val,X⁆ ∈ P.k) : X ∈ P.k := by
  let H := C.coords.symm (fun _ ↦ (1:ℂ))
  have hb := C.compact_fixed ⟨⁅H.val.val,X⁆,h⟩
  change matrixTheta side (C.phi ⁅H.val.val,X⁆).val = (C.phi ⁅H.val.val,X⁆).val at hb
  rw [LieEquiv.map_lie,matrixTheta_eq_self_iff] at hb
  apply (cartan_compact_iff_complexTheta_fixed P X).mpr
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi (complexificationLieEquiv P.theta X)).val = (C.phi X).val
  rw [C.theta,matrixTheta_eq_self_iff]
  intro i j hne
  have he : ⁅(C.phi H.val.val).val,(C.phi X).val⁆ i j = 0 := hb i j hne
  rw [C.diag,show C.coords H = _ from C.coords.apply_symm_apply _] at he
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  rcases i with i|i <;> rcases j with j|j
  · exact (hne rfl).elim
  · change 1 * _ - _ * -1 = (0 : ℂ) at he
    linear_combination (1/2 : ℂ) * he
  · change -1 * _ - _ * 1 = (0 : ℂ) at he
    linear_combination (-1/2 : ℂ) * he
  · exact (hne rfl).elim

include C in
theorem diagonal_isCartan : (diagonalCartan D).IsCartanSubalgebra := by
  refine ⟨(diagonalEquiv D).symm.injective.lieAlgebra_isNilpotent (R := ℂ),?_⟩
  refine le_antisymm ?_ (diagonalCartan D).le_normalizer
  intro X hX
  have hb (H : D.h) : ⁅H.val.val,X⁆ ∈ diagonalCartan D :=
    ((diagonalCartan D).mem_normalizer_iff' X).mp hX H.val.val ⟨H,rfl⟩
  have h : X ∈ P.k := by
    apply C.compact_of_scalar_bracket
    obtain ⟨Y,hY⟩ := hb (C.coords.symm fun _ ↦ 1)
    exact (show Y.val.val = _ from hY) ▸ Y.val.property
  let x : P.k := ⟨X,h⟩
  have hx : x ∈ D.h.normalizer := by
    apply (D.h.mem_normalizer_iff' x).mpr
    intro H hH
    obtain ⟨Y,hY⟩ := hb ⟨H,hH⟩
    have he : Y.val = ⁅H,x⁆ := Subtype.ext hY
    exact he ▸ Y.property
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hx
  exact ⟨⟨x,hx⟩,rfl⟩

def diagonalElement (x : Fin n → ℝ) : D.h := C.coords.symm fun i ↦ (x i : ℂ)

theorem diagonalElement_apply (x : Fin n → ℝ) (i : Fin n) :
    C.basis i (C.diagonalElement x) = (x i : ℂ) := by
  rw [C.basis_apply,diagonalElement,C.coords.apply_symm_apply]

theorem diagonal_positive {x : Fin n → ℝ} (hx : StrictAnti x) (α : D.h.root) :
    0 < (α.val (C.diagonalElement x)).re ↔ 0 < (α.val D.positiveElement).re := by
  obtain ⟨i,j,_,he⟩ := C.compact_root α
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) (C.diagonalElement x)).re ↔
    0 < ((α.val.toLinear : Module.Dual ℂ D.h) D.positiveElement).re
  rw [he,LinearMap.sub_apply,LinearMap.sub_apply,Complex.sub_re,Complex.sub_re,
    C.diagonalElement_apply,C.diagonalElement_apply,Complex.ofReal_re,Complex.ofReal_re,
    C.basis_apply,C.basis_apply,sub_pos,sub_pos]
  exact hx.lt_iff_gt.trans C.order.lt_iff_gt.symm

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- Perturb the shifted sites within their compact chamber. No ordering
of the two roots meeting a singular site is specified in advance. -/
theorem adapted_diagonal {x : Fin n → ℝ} (hx : StrictAnti x) :
    letI := C.diagonal_isCartan
    ∃ V : D.h, (∀ α : (diagonalCartan D).root, (α.val (diagonalEquiv D V)).re ≠ 0) ∧
      (∀ α : (diagonalCartan D).root, 0 < (α.val (diagonalEquiv D V)).re →
        0 ≤ (α.val (diagonalEquiv D (C.diagonalElement x))).re) ∧
      ∀ α : D.h.root, 0 < (α.val V).re ↔ 0 < (α.val D.positiveElement).re := by
  let _ := C.diagonal_isCartan
  let H := C.diagonalElement x
  let e := (diagonalEquiv D).toLinearEquiv
  let f (α : D.h.root) : Module.Dual ℂ (diagonalCartan D) :=
    let l := α.val.toLinear.comp e.symm.toLinearMap
    if 0 < (α.val D.positiveElement).re then l else -l
  have hp (α : D.h.root) (T : D.h) (hT : 0 < (α.val T).re ↔ 0 < (α.val D.positiveElement).re)
      (hne : (α.val T).re ≠ 0) : 0 < (f α (e T)).re := by
    simp only [f,LinearEquiv.coe_coe,LinearMap.neg_apply,LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply,apply_ite (fun m : Module.Dual ℂ (diagonalCartan D) ↦ m (e T))]
    split
    · exact hT.mpr ‹_›
    rw [Complex.neg_re,neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt (mt hT.mp ‹_›)) hne
  have hreg (α : D.h.root) : (α.val H).re ≠ 0 := by
    obtain ⟨i,j,hij,he⟩ := C.compact_root α
    change ((α.val.toLinear : Module.Dual ℂ D.h) H).re ≠ 0
    rw [he,LinearMap.sub_apply,Complex.sub_re,C.diagonalElement_apply,C.diagonalElement_apply,
      Complex.ofReal_re,Complex.ofReal_re]
    exact sub_ne_zero.mpr (hx.injective.ne hij)
  obtain ⟨V,hr,ha,hp'⟩ := exists_regular_adapted_element_prescribed (diagonalCartan D)
    (e H) (e D.positiveElement) f (fun α ↦ (hp α H (C.diagonal_positive hx α) (hreg α)).le)
    (fun α ↦ hp α _ Iff.rfl (D.regular α))
  refine ⟨e.symm V,?_,?_,?_⟩
  · simpa only [show diagonalEquiv D (e.symm V) = V from e.apply_symm_apply V] using hr
  · simpa only [show diagonalEquiv D (e.symm V) = V from e.apply_symm_apply V] using! ha
  intro α
  have h := hp' α
  by_cases hα : 0 < (α.val D.positiveElement).re
  · rw [iff_true_intro hα,iff_true]
    simpa only [f,if_pos hα,LinearMap.comp_apply,LinearEquiv.coe_coe] using! h
  rw [iff_false_intro hα,iff_false]
  simp only [f,if_neg hα,LinearMap.neg_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Complex.neg_re,neg_pos] at h
  exact not_lt_of_ge h.le

end StarCoordinates
end ClassicalFPP.SectionEight
