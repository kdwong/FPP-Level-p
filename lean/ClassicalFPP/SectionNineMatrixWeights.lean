import ClassicalFPP.SectionNineCompactRoots
import ClassicalFPP.CartanEigenspaces

/-! The noncompact weight spaces of SU*(2n). A matrix unit and
its negative Cartan transform give the primitive bivector. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

/-- A matrix unit and its Cartan transform have the same compact weight. -/
theorem unit_brackets {i j : J} {X : 𝔤} (hX : C.phi X = Matrix.single i j 1) (T : D.h) :
    ⁅((T : P.k) : 𝔤),X⁆ = (C.coord i - C.coord j) T • X ∧
    ⁅((T : P.k) : 𝔤),θ X⁆ = (C.coord i - C.coord j) T • θ X := by
  have hb : ⁅((T : P.k) : 𝔤),X⁆ = (C.coord i - C.coord j) T • X := by
    apply C.injective
    ext k l
    rw [C.bracket,map_smul, Matrix.smul_apply, smul_eq_mul,hX,
      LinearMap.sub_apply,C.coord_eval,C.coord_eval]
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l; rfl
      simp [Matrix.single_apply,Ne.symm hl]
    simp [Matrix.single_apply,Ne.symm hk]
  have he := congrArg (θ) hb
  rw [LieEquiv.map_lie,(cartan_compact_iff_complexTheta_fixed P _).mp T.val.property,
    map_smul] at he
  exact ⟨hb,he⟩

theorem projected_unit {i j : J} (hij : i ≠ j) (hne : i ≠ opposite j) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h,
      ⁅((T : P.k) : 𝔤),u⁆ = (C.coord i - C.coord j) T • u := by
  obtain ⟨X,hX⟩ := C.units i j hij
  refine ⟨X - θ X, ?_, ?_, ?_⟩
  · rw [cartan_noncompact_iff_complexTheta_neg (P := P),map_sub,
      parabolic_complexTheta_involutive (P := P) X, neg_sub]
  · intro h
    have he := C.theta X i j
    rw [← sub_eq_zero.mp h,hX] at he
    simp [Matrix.single_apply,hne,hne.symm] at he
  intro T
  obtain ⟨hb,he⟩ := C.unit_brackets hX T
  change LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) T.val.val (X - θ X) = _
  rw [map_sub,smul_sub]
  exact congrArg₂ (· - ·) hb he

theorem short_vector {v : Fin n → ℝ} (hv : Short v) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h,
      ⁅((T : P.k) : 𝔤),u⁆ = weight C.q v T • u := by
  cases hv with
  | diff i j h =>
    rw [map_sub]
    exact C.projected_unit (i := .inl i) (j := .inl j) (by simp [h]) (by simp [opposite])
  | sum i j h =>
    rw [map_add, ← sub_neg_eq_add]
    exact C.projected_unit (i := .inl i) (j := .inr j) (by simp) (by simp [opposite,h])
  | negSum i j h =>
    rw [map_neg,map_add,neg_add,← sub_eq_add_neg]
    exact C.projected_unit (i := .inr i) (j := .inl j) (by simp) (by simp [opposite,h])

theorem spectrum (x : Fin n → ℝ) (t : ℂ) (w : 𝔤) (hp : w ∈ P.p) (hn : w ≠ 0)
    (hw : ⁅(((TypeC.diag C.q x : D.h) : P.k) : 𝔤),w⁆ = t • w) :
    t.re = 0 ∨ ∃ b, Short b ∧ t.re = b ⬝ᵥ x := by
  obtain ⟨i,j,hij⟩ : ∃ i j, C.phi w i j ≠ 0 := by
    by_contra! h
    apply hn
    apply C.injective
    rw [map_zero]
    exact Matrix.ext h
  have hne : j ≠ opposite i := by rintro rfl; exact hij (C.vanishes hp _)
  have he := C.bracket (TypeC.diag C.q x) w i j
  rw [hw,map_smul,Matrix.smul_apply,smul_eq_mul,TypeC.diag,LinearEquiv.apply_symm_apply] at he
  rw [mul_right_cancel₀ hij he]
  rcases i with i|i <;> rcases j with j|j
  · rcases eq_or_ne i j with rfl|h
    · left; simp
    exact Or.inr ⟨_,.diff i j h,by simp [diagonalEntries,sub_dotProduct]⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact Or.inr ⟨_,.sum i j h,by simp [diagonalEntries,add_dotProduct]⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact Or.inr ⟨_,.negSum i j h,by
      simp [diagonalEntries,neg_dotProduct,add_dotProduct]; ring⟩
  rcases eq_or_ne i j with rfl|h
  · left; simp
  exact Or.inr ⟨_,.diff j i h.symm,by simp [diagonalEntries,sub_dotProduct]; ring⟩

def coordinates : Coordinates D n where
  q := C.q
  roots α h := by
    obtain ⟨a,ha,he⟩ := C.positive_root α h
    exact ⟨a,ha,he,C.coroot α he⟩
  spectrum := C.spectrum
  vector _ := C.short_vector

end Matrices
end TypeC
end ClassicalFPP.SectionNine
