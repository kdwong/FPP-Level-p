import AlgebraicFPP.SpinPlaneSpectrum

/-! Both spin signs and a defining weight on a simultaneous circle. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes

def HalfAngular (z : ℂ) : Prop := ∃ p : ℤ, |p| = 1 ∧ z = p / 2

def VectorAngular (z : ℂ) : Prop := ∃ r : ℤ, |r| ≤ 1 ∧ z = r

def SpinAngular (z : ℂ) : Prop :=
  ∃ x y, HalfAngular x ∧ HalfAngular y ∧ z = x+y

def LineAngular (z : ℂ) : Prop :=
  ∃ n : ℤ, LineWeight n ∧ z = n

theorem lineAngular_add {x y : ℂ} (hx : VectorAngular x) (hy : SpinAngular y) :
    LineAngular (x+y) := by
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨u,v,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,rfl⟩ := hy
  obtain ⟨n,hn,he⟩ := line_weight_integral hp hq hr
  refine ⟨n,hn,?_⟩
  have hc : 2 * (n : ℂ) = (p : ℂ) + 2 * (r : ℂ) + (q : ℂ) := by exact_mod_cast he
  linear_combination (-1/2) * hc

theorem SpinAngular.line {x : ℂ} (hx : SpinAngular x) : LineAngular x := by
  simpa only [zero_add] using lineAngular_add (x := 0) ⟨0,by norm_num,by simp⟩ hx

theorem LineAngular.negative {x : ℂ} (hx : LineAngular x) : LineAngular (-x) := by
  obtain ⟨n,⟨p,q,r,hp,hq,hr,he⟩,rfl⟩ := hx
  refine ⟨-n,⟨-p,-q,-r,?_,?_,?_,?_⟩,by simp⟩
  · simpa only [abs_neg] using hp
  · simpa only [abs_neg] using hq
  · simpa only [abs_neg] using hr
  · omega

theorem LineAngular.of_int {n : ℤ} (h : LineAngular (n : ℂ)) : LineWeight n := by
  obtain ⟨m,hm,he⟩ := h
  have : n = m := by exact_mod_cast he
  exact this.symm ▸ hm

end ClassicalFPP.SectionSeven.Axes
