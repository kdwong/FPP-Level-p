import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSublistTensor

/-! The restricted action of the Lie algebra on the selected planes. -/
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

variable {n : ℕ} (b : Fin n ↪ Fin r)
  {B' l' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l'] [LieAlgebra ℂ l']
  {P' : GKCoordinates B' l'} [ρ' : P'.Presentation] {Y : Representations.{0} P'}
  {p' : Fin n → l' →ₗ⁅ℂ⁆ planeLie}
  {c' : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B'}
  {χ' : GroupLike ℂ B'} (U : DiscretePlaneTensorRealization Y (k ∘ b) p' c' χ')

theorem cutTensor_update (u : Fin r → Bool × ℕ) (i : Fin n) (w : Bool × ℕ) :
    cutTensor T b U (T.basis (Function.update u (b i) w)) =
      U.basis (Function.update (u ∘ b) i w) ⊗ₜ[ℂ] outside b u := by
  rw [cutTensor_apply]
  have on : Function.update u (b i) w ∘ b = Function.update (u ∘ b) i w := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [h,b.injective.ne h]
  have off : (parts b (Function.update u (b i) w)).2 = (parts b u).2 := by
    funext j
    exact Function.update_of_ne (fun h ↦ j.property ⟨i,h.symm⟩) _ _
  simp only [on,outside,off]

theorem cutTensor_lie (v : l) (v' : l')
    (h : ∀ i, p (b i) v = p' i v')
    (h₀ : ∀ j, j ∉ Set.range b → p j v = 0) (z : Z.V) :
    cutTensor T b U (Z.action v z) =
      (Y.action v').rTensor (ExteriorSpace b) (cutTensor T b U z) := by
  suffices eq : (cutTensor T b U).comp (Z.action v) =
      ((Y.action v').rTensor (ExteriorSpace b)).comp (cutTensor T b U) from
    LinearMap.congr_fun eq z
  apply T.basis.ext
  intro u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,T.lie,map_sum,cutTensor_apply,
    LinearMap.rTensor_tmul,U.lie,TensorProduct.sum_tmul]
  symm
  refine Fintype.sum_of_injective b b.injective _ _ ?_ ?_
  · intro j hj
    rw [h₀ j hj,map_zero,LinearMap.zero_apply,map_zero,map_zero]
  intro i
  simp only [h,Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    TensorProduct.sum_tmul, map_sum,map_smul,cutTensor_update, TensorProduct.smul_tmul']

#print axioms cutTensor_lie
end PlaneTensor
end ClassicalFPP.SectionSeven
