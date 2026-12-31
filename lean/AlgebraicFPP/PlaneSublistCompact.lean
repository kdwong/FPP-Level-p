import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSublistLie

/-! The compact action on a sublist of planes. -/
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

theorem cutTensor_point (hk : ∀ i, 0 < k i) (q : B →ₐ[ℂ] ℂ) (q' : B' →ₐ[ℂ] ℂ)
    (hχ : q χ.val = q' χ'.val)
    (h : ∀ i, planeOrthogonalGenericMatrix.map (q.comp (c (b i)).toAlgHom) =
      planeOrthogonalGenericMatrix.map (q'.comp (c' i).toAlgHom))
    (h₀ : ∀ j, j ∉ Set.range b → planeOrthogonalGenericMatrix.map (q.comp (c j).toAlgHom) = 1)
    (z : Z.V) : cutTensor T b U (atPoint q Z.coaction z) =
      (atPoint q' Y.coaction).rTensor (ExteriorSpace b) (cutTensor T b U z) := by
  have off (j : Fin r) (hj : j ∉ Set.range b) (m : ℕ) (t s : Bool) :
      q (c j (planeOrthogonalPowerCoefficient (k j + 2 * m) t s)) =
        if t = s then 1 else 0 := by
    have hM := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      M (if t then 0 else 1) (if s then 0 else 1)) (h₀ j hj)
    change q (c j (planeOrthogonalGenericMatrix
      (if t then 0 else 1) (if s then 0 else 1) ^ (k j + 2*m))) = _
    rw [map_pow, map_pow,show q (c j (planeOrthogonalGenericMatrix (if t then 0 else 1)
      (if s then 0 else 1))) = _ from hM]
    have hk' := (hk j).ne'
    cases t <;> cases s <;> simp [hk']
  have on (i : Fin n) (m : ℕ) (t s : Bool) :
      q (c (b i) (planeOrthogonalPowerCoefficient m t s)) =
        q' (c' i (planeOrthogonalPowerCoefficient m t s)) := by
    have hM := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      M (if t then 0 else 1) (if s then 0 else 1)) (h i)
    unfold planeOrthogonalPowerCoefficient
    rw [map_pow,map_pow,map_pow,map_pow]
    exact congrArg (fun x : ℂ ↦ x ^ m) hM
  suffices eq : (cutTensor T b U).comp (atPoint q Z.coaction) =
      ((atPoint q' Y.coaction).rTensor (ExteriorSpace b)).comp (cutTensor T b U) from
    LinearMap.congr_fun eq z
  apply T.basis.ext
  intro u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,cutTensor_apply,LinearMap.rTensor_tmul]
  change cutTensor T b U (LinearMap.tensorComponent q.toLinearMap (Z.coact _)) =
    LinearMap.tensorComponent q'.toLinearMap (Y.coact _) ⊗ₜ[ℂ] _
  rw [T.coaction,U.coaction,map_sum,map_sum,map_sum,TensorProduct.sum_tmul]
  let a : Fin r → Bool := fun j ↦ (u j).1
  let d := fun t : Fin n → Bool ↦ Function.extend b t a
  have hd : ∀ t i, d t (b i) = t i := fun t i ↦ b.injective.extend_apply t a i
  have hf : ∀ t j, j ∉ Set.range b → d t j = a j :=
    fun t j hj ↦ Function.extend_apply' (f := b) t a j hj
  have hin : Function.Injective d := by
    intro t t' he
    exact funext fun i ↦ (hd _ _).symm.trans ((congrFun he (b i)).trans (hd _ _))
  symm
  refine Fintype.sum_of_injective d hin _ _ ?_ ?_
  · intro t ht
    obtain ⟨j,hj,hne⟩ : ∃ j, j ∉ Set.range b ∧ t j ≠ a j := by
      by_contra! hn
      apply ht
      refine ⟨t ∘ b,funext fun j ↦ ?_⟩
      by_cases hj : j ∈ Set.range b
      · obtain ⟨i,rfl⟩ := hj
        exact hd _ _
      exact (hf _ j hj).trans (hn j hj).symm
    simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_mul,map_prod]
    have hp : (∏ i, q (c i
        (planeOrthogonalPowerCoefficient (k i + 2 * (u i).2) (t i) (u i).1))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [off j hj,if_neg hne])
    rw [hp,mul_zero,zero_smul,map_zero]
  intro t
  have hp : (∏ i, q' (c' i
      (planeOrthogonalPowerCoefficient (k (b i) + 2 * (u (b i)).2) (t i) (u (b i)).1))) =
      ∏ j, q (c j (planeOrthogonalPowerCoefficient (k j + 2 * (u j).2) (d t j) (u j).1)) := by
    apply Fintype.prod_of_injective b b.injective
    · intro j hj
      rw [hf t j hj,off j hj,if_pos rfl]
    intro i
    rw [hd,on]
  have ht : outside b (fun j ↦ (d t j,(u j).2)) = outside b u := by
    have he : (parts b (fun j ↦ (d t j,(u j).2))).2 = (parts b u).2 := by
      funext j
      exact Prod.ext (hf t j j.property) rfl
    simp only [outside,he]
  simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_mul,map_prod,
    Function.comp_def,map_smul,cutTensor_apply,ht,hχ,hd,hp,TensorProduct.smul_tmul']

#print axioms cutTensor_point
end PlaneTensor
end ClassicalFPP.SectionSeven
