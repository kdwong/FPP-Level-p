import ClassicalFPP.ParabolicRhoDeformation
import ClassicalFPP.SectionSixCutRoots

/-! Positivity of a coordinate of the radical half-sum follows
from the two long coroots obtained by adjoining a zero coordinate. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ

local notation "R" => Q.C.rootSystem

theorem positive_rhoU_coordinate {I E : Type} [Fintype I] [DecidableEq I]
    (e : Basis I ℂ (Dual ℂ Q.C.h))
    (he : Set.range (R).root = compactRowCoordinateRoots E e)
    (H : Q.C.h)
    (h : ∀ α, 0 < ((R).root α H).re → 0 < ((R).root α Q.grading).re)
    {i j : I} (hi : 0 < (e i H).re) (hj : (e j H).re = 0) :
    0 < (e.repr Q.rhoU i).re := by
  have hij : i ≠ j := by rintro rfl; exact (ne_of_gt hi) hj
  have hd : 0 < ((e i - e j) H).re := by
    rwa [LinearMap.sub_apply,Complex.sub_re,hj,sub_zero]
  have hs : 0 < ((e i + e j) H).re := by
    rwa [LinearMap.add_apply,Complex.add_re,hj,add_zero]
  have hne (x : Dual ℂ Q.C.h) (hx : 0 < (x H).re) : x ≠ 0 := by
    rintro rfl
    exact (lt_irrefl 0) hx
  obtain ⟨α,hα⟩ : e i - e j ∈ Set.range (R).root := by
    rw [he]
    exact ⟨hne _ hd,Or.inr ⟨i,j,hij,Or.inl rfl⟩⟩
  obtain ⟨β,hβ⟩ : e i + e j ∈ Set.range (R).root := by
    rw [he]
    exact ⟨hne _ hs,Or.inr ⟨i,j,hij,Or.inr (Or.inl rfl)⟩⟩
  have ha : 0 < ((R).coroot' α Q.rhoU).re :=
    Q.rhoU_radical_coroot_pos ⟨α,h α (by rwa [hα])⟩
  have hb : 0 < ((R).coroot' β Q.rhoU).re :=
    Q.rhoU_radical_coroot_pos ⟨β,h β (by rwa [hβ])⟩
  rw [complex_orthogonal_difference_corootFunctional (R) E e he α i j hij hα,
    LinearMap.sub_apply,Complex.sub_re,Basis.coord_apply,Basis.coord_apply] at ha
  rw [complex_orthogonal_sum_corootFunctional (R) E e he β i j hij hβ,
    LinearMap.add_apply,Complex.add_re,Basis.coord_apply,Basis.coord_apply] at hb
  linarith

/-- If each member of an infinite arithmetic progression of weights
has some zero coordinate, one of the coordinates vanishes identically. -/
theorem fixed_zero_coordinate {I : Type} [Fintype I] (x y : I → ℂ)
    (hz : ∀ n : ℕ, ∃ i, x i + (2 * (n : ℂ)) * y i = 0) :
    ∃ i, x i = 0 ∧ y i = 0 := by
  choose f hf using hz
  have hn : ¬ Function.Injective f := fun h ↦
    not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) (Finite.of_injective f h)
  obtain ⟨m,n,hmn,hm⟩ := Function.not_injective_iff.mp hn
  have hm' := hf m
  rw [hmn] at hm'
  have he : ((m : ℂ) - (n : ℂ)) * y (f n) = 0 := by
    linear_combination (1/2 : ℂ) * hm' - (1/2 : ℂ) * hf n
  have hy : y (f n) = 0 := (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hm))
  exact ⟨f n,by simpa [hy] using hf n,hy⟩

end ClassicalFPP.SectionSix
