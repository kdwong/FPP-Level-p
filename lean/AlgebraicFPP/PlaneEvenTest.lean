import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenCoroot

/-! Dominant test vectors in the signed even row. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V)


  (o : PlaneSigns r b 0 1)


def evenTest (T : Basis (Fin r ⊕ Fin b) ℂ V) (t : Fin r → ℤ) :=
  ∑ k, (t k : ℂ) • T (.inl k)

theorem evenTest_left (t : Fin r → ℤ) (k : Fin r) :
    E.dualBasis (.inl k) (evenTest (signedAxes E o) t) =
    if o.top.flip k then -(t k:ℂ) else (t k:ℂ) := by
  have he : (signedAxes E o).dualBasis (.inl k) (evenTest (signedAxes E o) t) = (t k:ℂ) := by
    simp [evenTest, map_sum,smul_eq_mul,Finsupp.single_apply]
  rw [dual_left] at he
  split at he <;> simp_all [neg_eq_iff_eq_neg]

theorem evenTest_right (t : Fin r → ℤ) (k : Fin b) :
    E.dualBasis (.inr k) (evenTest (signedAxes E o) t) = 0 := by
  have he : (signedAxes E o).dualBasis (.inr k) (evenTest (signedAxes E o) t) = 0 := by
    simp [evenTest, map_sum,smul_eq_mul,Finsupp.single_apply]
  rw [signedAxes_dual,PlaneSigns.apply] at he
  simpa [Units.smul_def] using he

private theorem orderedTest {t : Fin r → ℤ} (ht : DDominant t) {i j : Fin r} (hij : i < j) :
    |(E.dualBasis (.inl j) (evenTest (signedAxes E o) t)).re| ≤
    (E.dualBasis (.inl i) (evenTest (signedAxes E o) t)).re := by
  have h : |(t j:ℝ)| ≤ (t i : ℝ) := by
    apply abs_le'.mpr
    constructor
    · exact_mod_cast (show t j ≤ t i by simpa using ht i j hij 1 (.inl rfl))
    · exact_mod_cast (show -t j ≤ t i by simpa using ht i j hij (-1) (.inr rfl))
  rw [evenTest_left,evenTest_left,if_neg (even_first o hij)]
  split <;> simpa using h

theorem PlaneChamber.even_test {H : V} (h : PlaneChamber E H)
    {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
      compactRowCoordinateRoots (Fin 1) (fun i ↦ E.dualBasis (.inr i)))
    (hn : (γ H).re < 0) {t : Fin r → ℤ} (ht : DDominant t) :
    (γ (evenTest (signedAxes E o) t)).re ≤ 0 := by
  rcases hg with hg | hg
  · rcases hg.2 with ⟨⟨k⟩,_⟩|⟨i,j,hij,rfl|rfl|rfl⟩
    · exact Fin.elim0 k
    · simp only [LinearMap.sub_apply,Complex.sub_re,sub_neg] at hn
      have he := (abs_le'.mp (orderedTest E o ht (h.left.lt_iff_gt.mp hn))).1
      simpa [sub_nonpos] using he
    · simp only [LinearMap.add_apply,Complex.add_re] at hn
      linarith [h.positive (.inl i),h.positive (.inl j)]
    · simp only [LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re]
      rcases hij.lt_or_gt with h'|h' <;> linarith [(abs_le'.mp (orderedTest E o ht h')).2]
  rcases hg.2 with ⟨_,i,rfl|rfl⟩|⟨i,j,_,rfl|rfl|rfl⟩ <;> simp only [evenTest_right,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.sub_apply] <;> simp

end ClassicalFPP.SectionSeven
