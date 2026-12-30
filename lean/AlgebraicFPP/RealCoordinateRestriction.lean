import SharedGK.Modules.Basic
import ClassicalFPP.ComplexCoordinateConjugation

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open scoped ComplexConjugate
open CoordinateConjugation (complexification complexification_tmul)
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

/-- The natural inclusion into a complexification is injective. -/
theorem scalar_injective (V : Type) [AddCommGroup V] [Module ℝ V] :
    Function.Injective (fun v : V ↦ (1 : ℂ) ⊗ₜ[ℝ] v) := by
  let u := (TensorProduct.lid ℝ V).toLinearMap.comp (Complex.reLm.rTensor V)
  have h (v : V) : u (1 ⊗ₜ[ℝ] v) = v := by
    simp [u,LinearMap.rTensor_tmul]
  exact Function.LeftInverse.injective (g := u) h

private theorem exists_double (x : ℂ ⊗[ℝ] B) :
    ∃ b : B, x + (complexification B).equiv x = (1 : ℂ) ⊗ₜ[ℝ] b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,add_add_add_comm,ha,hb,TensorProduct.tmul_add]⟩
  | tmul z b =>
    refine ⟨(2*z.re : ℝ) • b,?_⟩
    rw [complexification_tmul,← TensorProduct.add_tmul,← TensorProduct.smul_tmul,
      Complex.add_conj]
    simp [Complex.real_smul]

theorem exists_real (x : ℂ ⊗[ℝ] B) (hx : (complexification B).equiv x = x) :
    ∃ b : B, (1 : ℂ) ⊗ₜ[ℝ] b = x := by
  obtain ⟨a,ha⟩ := exists_double x
  refine ⟨(2⁻¹ : ℝ) • a,?_⟩
  rw [TensorProduct.tmul_smul,← ha,hx,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Restriction of a conjugation-equivariant morphism to the real
coordinate algebras. -/
theorem real_algebra_map (f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] (ℂ ⊗[ℝ] B))
    (hf : ∀ x, (complexification B).equiv (f x) = f ((complexification A).equiv x)) :
    ∃ r : A →ₐ[ℝ] B, ∀ a : A, (1 : ℂ) ⊗ₜ[ℝ] r a = f (1 ⊗ₜ[ℝ] a) := by
  let m : A →ₐ[ℝ] (ℂ ⊗[ℝ] B) := (f.restrictScalars ℝ).comp Algebra.TensorProduct.includeRight
  let u : B →ₐ[ℝ] (ℂ ⊗[ℝ] B) := Algebra.TensorProduct.includeRight
  have hu : Function.Injective u := scalar_injective B
  have hm (a : A) : ∃ b : B, u b = m a := by
    apply exists_real (f (1 ⊗ₜ[ℝ] a))
    rw [hf,complexification_tmul,map_one]
  choose r hr using hm
  exact ⟨{
    toFun := r
    map_one' := hu (by rw [hr,map_one,map_one])
    map_mul' := fun x y ↦ hu (by rw [hr,map_mul,map_mul,hr,hr])
    map_zero' := hu (by rw [hr,map_zero,map_zero])
    map_add' := fun x y ↦ hu (by rw [hr,map_add,map_add,hr,hr])
    commutes' := fun z ↦ hu (by rw [hr,AlgHom.commutes,AlgHom.commutes]) },hr⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
