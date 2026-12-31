import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneToralRegular
import AlgebraicFPP.PlaneLaurentSurjection

/-! Regularity of the diagonal rotations on the generated group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open SectionSeven.Axes ABPTV.InvariantDifferentials CompactFactor RationalComodule Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "T" => DiagonalLaurentCoordinate (Fin n)
local notation "ι" => Fin n × Bool
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A

theorem spin_weight_vector (i : Fin n) (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ v : (ι) → ℂ, v ≠ 0 ∧ ∀ j : Fin n,
      (Complex.I • skewUnit (j,true) (j,false)) *ᵥ v =
      (((Pi.single i e : Fin n → ℤ) j):ℂ) • v := by
  let v : (ι) → ℂ := fun k ↦ if k.1 = i then
    if k.2 then (e:ℂ) * Complex.I else 1 else 0
  refine ⟨v, fun hv ↦ ?_, fun j ↦ ?_⟩
  · simpa [v] using congrFun hv (i,false)
  rw [Matrix.smul_mulVec,skewUnit,Matrix.sub_mulVec,Matrix.single_mulVec,Matrix.single_mulVec]
  by_cases h : j = i
  · subst j
    funext ⟨k,b⟩
    by_cases hk : k = i
    · subst k
      cases b <;> rcases he with rfl|rfl <;>
        simp [v,Pi.single_apply,Complex.I_mul_I]
    · simp [v,hk,Pi.single_apply,Ne.symm hk]
  · simp [v,h,Pi.single_apply,Ne.symm h]

theorem toral_surjective {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (s : A →ₐc[ℂ] (T))
    (f : ((ι) → ℂ) →ₗ[ℂ] V) (hf : Function.Injective f)
    (h : letI := c
         ∀ i v, lieAction V (coordinateTangentMap s (diagonalLaurentTangent i)) (f v) =
           f ((Complex.I • skewUnit (i,true) (i,false)) *ᵥ v)) :
    Function.Surjective s := by
  apply laurent_surjection
  intro i e he
  obtain ⟨v,hv,hw⟩ := spin_weight_vector i e he
  apply laurent_from_weight s c _ (f v) (fun hx ↦ hv (hf (hx.trans (map_zero f).symm)))
  intro j
  rw [h,hw,map_smul]

#print axioms toral_surjective
end ClassicalFPP.OrdinaryGrading.PlaneRotation
