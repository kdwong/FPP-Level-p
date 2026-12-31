import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTemperedBlock
import Mathlib.Analysis.Complex.Circle

/-! The level-one character in Theorem 6.1 of Adams, van Leeuwen,
Trapa and Vogan. We use the imaginary cover as in (6.4a). The split
character is trivial after removal of the common exponents. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven.PlaneCartan
variable {ι : Type} [Fintype ι]

/-- On each two-plane the imaginary root is the quotient of the two
eigencharacters of the rotation. -/
def imaginaryCover (ι : Type) [Fintype ι] : Subgroup ((ι → Circle) × Circle) where
  carrier := {p | p.2 ^ 2 = ∏ i, p.1 i ^ 2}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨u,z⟩ ⟨v,w⟩ (hu : z ^ 2 = ∏ i, u i ^ 2) (hv : w ^ 2 = ∏ i, v i ^ 2)
    change (z*w)^2 = ∏ i, (u i * v i)^2
    simp only [mul_pow,hu,hv,Finset.prod_mul_distrib]
  inv_mem' := by
    rintro ⟨u,z⟩ (hu : z ^ 2 = ∏ i, u i ^ 2)
    change z⁻¹ ^ 2 = ∏ i, (u i)⁻¹ ^ 2
    simp only [inv_pow,hu,Finset.prod_inv_distrib]

def liftRotations (u : ι → Circle) : imaginaryCover ι :=
  ⟨(u,∏ i, u i),by
    change (∏ i, u i)^2 = ∏ i, u i ^ 2
    rw [Finset.prod_pow]⟩

def levelOne (d : ι → ℤ) : imaginaryCover ι →* Circle where
  toFun p := p.val.2 * ∏ i, p.val.1 i ^ (d i - 1)
  map_one' := by simp
  map_mul' p q := by
    simp only [Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,mul_zpow,
      Finset.prod_mul_distrib]
    ac_rfl

theorem continuous_levelOne (d : ι → ℤ) : Continuous (levelOne d) := by
  change Continuous (fun p : imaginaryCover ι ↦ p.val.2 * ∏ i, p.val.1 i ^ (d i - 1))
  fun_prop

/-- The central kernel acts through the tautological character. -/
theorem level_kernel (d : ι → ℤ) (p : imaginaryCover ι) (hp : p.val.1 = 1) :
    levelOne d p = p.val.2 := by
  change p.val.2 * (∏ i, p.val.1 i ^ (d i - 1)) = _
  simp [hp]

theorem on_rotations (d : ι → ℤ) (u : ι → Circle) :
    levelOne d (liftRotations u) = ∏ i, u i ^ (d i) := by
  change (∏ i, u i) * (∏ i, u i ^ (d i - 1)) = _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [zpow_sub,zpow_one]
  group

theorem on_axis (d : ι → ℤ) (i : ι) (t : ℝ) :
    levelOne d (liftRotations (fun j ↦ if j = i then Circle.exp t else 1)) =
      Circle.exp ((d i : ℝ) * t) := by
  rw [on_rotations,Finset.prod_eq_single i]
  · simp [← zsmul_eq_mul,Circle.exp_zsmul]
  · intro j _ hji
    simp [hji]
  simp

/-- In imaginary-cover coordinates, the conditions of Theorem 6.1
on the full product of general linear groups. -/
def DiscreteParameter {δ : Type} (blocks : ι → δ) (d : ι → ℤ) : Prop :=
  RegularImaginary blocks d ∧
  ∃ χ : imaginaryCover ι →* Circle, Continuous χ ∧
    (∀ p, p.val.1 = 1 → χ p = p.val.2) ∧
    ∀ i t, χ (liftRotations (fun j ↦ if j = i then Circle.exp t else 1)) =
      Circle.exp ((d i : ℝ) * t)

theorem of_regular {δ : Type} {blocks : ι → δ} {d : ι → ℤ}
    (h : RegularImaginary blocks d) : DiscreteParameter blocks d :=
  ⟨h,levelOne d,continuous_levelOne _,level_kernel _,on_axis d⟩

theorem parameter_conditions {δ : Type} (b : ι → δ)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) :
    RegularImaginary b (angular l) ∧
    ∃ χ : imaginaryCover ι →* Circle, Continuous χ ∧
      (∀ p, p.val.1 = 1 → χ p = p.val.2) ∧
      ∀ i t, χ (liftRotations (fun j ↦ if j = i then Circle.exp t else 1)) =
        Circle.exp (((l i : ℝ) - 1) * t) := by
  refine ⟨regular_angular b l hl,levelOne (angular l),continuous_levelOne _,
    level_kernel _,?_⟩
  intro i t
  simpa [angular] using on_axis (angular l) i t

#print axioms parameter_conditions
end ClassicalFPP.SectionSeven.PlaneCartan
