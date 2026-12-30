import ClassicalFPP.ComplexMomentsActions
import ClassicalFPP.SphericalMomentsGroupIntegral

/-! The normalized integral on an algebraic compact subgroup. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open RationalComodule CompactHecke
variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] (hB : AlgebraicPointsSeparate B)

theorem finite_rotations {ι : Type*} [Fintype ι] (T : AlgebraicGroupLieAlgebra ℂ B)
    (E F : ι → AlgebraicGroupLieAlgebra ℂ B) :
    FiniteOrbits (horizontal (fun i ↦ rotation hB (E i)) (fun i ↦ rotation hB (F i)))
      (rotation hB T).toLinearMap := by
  intro f
  obtain ⟨W,hW,hf⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem
    (k := ℂ) f
  refine ⟨W.toSubmodule,hf,hW,?_,fun g hg ↦ rotation_mem hB W T hg⟩
  intro g hg
  rw [horizontal_apply]
  exact W.toSubmodule.sum_mem fun i _ ↦
    rotation_mem hB W (F i) (rotation_mem hB W (E i) hg)

theorem group_integral (Λ : Module.Dual ℂ B) (h₁ : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (z w : B) {ι : Type*} [Fintype ι] (T : AlgebraicGroupLieAlgebra ℂ B)
    (E F : ι → AlgebraicGroupLieAlgebra ℂ B) {a : ℝ}
    (h : Coordinates z w (rotation hB T) (fun i ↦ rotation hB (E i))
      (fun i ↦ rotation hB (F i)) a)
    (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x + (a+1)) (hy : 0 < y + (a+1)) :
    ∃ φ : Module.Dual ℂ B, φ 1 = 1 ∧
      ∀ f, Value (x:ℂ) y (fun m n ↦ normalized Λ z w m n f) (φ f) :=
  integral Λ (integral_rotation hB Λ hΛ T) (fun i ↦ integral_rotation hB Λ hΛ (E i))
    (fun i ↦ integral_rotation hB Λ hΛ (F i)) h ha h₁ (finite_rotations hB T E F)
    (regular_real hx) (regular_real hy)

theorem integrate_field (Λ : Module.Dual ℂ B) (hΛ : IsLeftIntegral (toConv Λ))
    (z w : B) {x y : ℂ} {φ : Module.Dual ℂ B}
    (hφ : ∀ f, Value x y (fun m n ↦ normalized Λ z w m n f) (φ f))
    {κ : Type} [Fintype κ] (Y : κ → AlgebraicGroupLieAlgebra ℂ B) (b : κ → B) (r s : B)
    (hr : ∑ i, b i * compactLeftDifferential (Y i) z = z*r)
    (hs : ∑ i, b i * compactLeftDifferential (Y i) w = w*s) (χ : ℂ) (f : B) :
    φ ((χ • (1 : B) + (∑ i, compactLeftDifferential (Y i) (b i)) + x • r + y • s) * f +
      field (fun i ↦ rotation hB (Y i)) b f) = χ * φ f := by
  let A (i) := rotation hB (Y i)
  let c := ∑ i, A i (b i)
  have hA : ∀ i g, Λ (A i g) = 0 := fun i ↦ integral_rotation hB Λ hΛ (Y i)
  have hv (g : B) : Λ ((-field A b) g) = Λ (c*g) := by
    change Λ (-(field A b g)) = _
    rw [map_neg,field_integral Λ A b hA,neg_mul,map_neg,neg_neg]
  have hz : (-field A b) z = -(z*r) := by
    change -(field A b z) = _
    rw [field_apply]
    exact congrArg Neg.neg hr
  have hw : (-field A b) w = -(w*s) := by
    change -(field A b w) = _
    rw [field_apply]
    exact congrArg Neg.neg hs
  have he := infinitesimal Λ hφ (-field A b) hv hz hw f
  change φ (-(field A b f)) = _ at he
  rw [map_neg] at he
  change φ ((χ • (1:B) + c + x • r + y • s) * f + field A b f) = _
  simp only [add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul]
  linear_combination -he

end ClassicalFPP.ComplexMoments
