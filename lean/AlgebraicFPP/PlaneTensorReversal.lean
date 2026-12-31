import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorRotation
import AlgebraicFPP.RealPlaneTensorPoints

/-! Action of independent reflections on the initial coefficient of a tensor of planes. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open SectionNine.TypeBD.Matrices.PlaneSigns
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

theorem reversal_support (hk : ∀ i, 0 < k i) (q : B →ₐ[ℂ] ℂ) (a : Fin r → ℤˣ)
    (hq : ∀ i, q (c i planeOrthogonalGenericMatrix.det) = (a i).val)
    (u : Fin r → Bool × ℕ) (hu : u ≠ index a 0) :
    T.basis.coord (index 1 0) (atPoint q Z.coaction (T.basis u)) = 0 := by
  change T.basis.coord _ (LinearMap.tensorComponent q.toLinearMap (Z.coact _)) = 0
  rw [T.coaction,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod,map_smul]
  let m := fun i ↦ k i + 2 * (u i).2
  by_cases hx : ∏ i, q (c i (planeOrthogonalPowerCoefficient (m i) (t i) (u i).1)) = 0
  · dsimp [m] at hx
    rw [hx,mul_zero,zero_smul]
  have ne : index 1 0 ≠ fun i ↦ (t i,(u i).2) := by
    intro he
    apply hu
    funext i
    have ht := congrFun he i
    have hs := tensor_orientation (fun i ↦ q.comp (c i).toAlgHom) m
      (fun j ↦ Nat.add_pos_left (hk j) _) t (fun j ↦ (u j).1) hx i
    change sign (t i) = q (c i planeOrthogonalGenericMatrix.det) * sign (u i).1 at hs
    rw [hq,← show (index 1 0 i).1 = t i from congrArg Prod.fst ht,sign_index] at hs
    have h₂ := congrArg Prod.snd ht.symm
    refine Prod.ext (same_sign ?_) h₂
    rw [sign_index]
    rcases Int.units_eq_one_or (a i) with h|h <;> simp [h] at hs ⊢ <;> first | exact hs.symm | exact hs | linear_combination -hs | linear_combination hs
  simp [Basis.coord_apply,ne]

theorem reversal (hk : ∀ i, 0 < k i) (q : B →ₐ[ℂ] ℂ) (a : Fin r → ℤˣ)
    (hq : ∀ i, q (c i planeOrthogonalGenericMatrix.det) = (a i).val) :
    ∃ D : W ≃ₗ[ℂ] W, ∀ z : Z.V ⊗[ℂ] W, entry T.basis (index a 0) z =
      D (entry T.basis (index 1 0) ((atPoint q Z.coaction).rTensor W z)) := by
  let y := index (r := r) 1 0
  let ρ₀ := atPoint q Z.coaction
  let b := T.basis.coord y (ρ₀ (T.basis (index a 0)))
  have hc (i) : T.basis.coord y (ρ₀ (T.basis i)) = b * T.basis.coord (index a 0) (T.basis i) := by
    by_cases h : i = index a 0
    · rw [h]
      simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,mul_one]
      rfl
    rw [reversal_support T hk q a hq i h]
    simp [Basis.coord_apply,Ne.symm h]
  have hb : b ≠ 0 := by
    intro hz
    have eq : (T.basis.coord y).comp ρ₀ = 0 := by
      apply T.basis.ext
      intro i
      rw [LinearMap.comp_apply,hc,hz,zero_mul,LinearMap.zero_apply]
    let g := WithConv.toConv q
    have h := LinearMap.congr_fun eq (atPoint g⁻¹.ofConv Z.coaction (T.basis y))
    change T.basis.coord y (atPoint g.ofConv Z.coaction _) = 0 at h
    rw [←atPoint_convMul,mul_inv_cancel,atPoint_convOne] at h
    simp [Basis.coord_apply] at h
  let D := LinearEquiv.smulOfNeZero ℂ W b hb
  refine ⟨D.symm,fun z ↦ ?_⟩
  apply D.injective
  rw [LinearEquiv.apply_symm_apply,entry_left T.basis ρ₀ _ _ b hc]
  rfl

#print axioms reversal
end PlaneTensor
end ClassicalFPP.SectionSeven
