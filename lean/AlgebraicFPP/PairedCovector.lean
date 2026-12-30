import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTensorTranspose
import ClassicalFPP.CartanEigenspaces
import Mathlib.LinearAlgebra.Projection

/-! The differential of translation on the paired split axes, extended
by zero on the compact summand. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SectionSix LieAlgebra RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n c : ℕ} {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "b₀" => pairedBasis n c
local notation "σ₀" => complexificationConjugation g₀
local notation "θ₀" => complexificationLieEquiv P.theta

variable (J : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
  (e : Fin c ↪ Fin n) (I : Finset (Fin c))

/-- Projection along the compact summand, in tensor coordinates. -/
def pairedRestriction : (𝔤) →ₗ[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) :=
  J.symm.toLinearMap.comp (P.p.projectionOnto P.k.toSubmodule P.isCompl_k_p.symm)

theorem pairedRestriction_left (v) : pairedRestriction J (J v).val = v := by
  rw [pairedRestriction, LinearMap.comp_apply, Submodule.projectionOnto_apply_left]
  exact J.symm_apply_apply v

theorem pairedRestriction_right (x : P.k) : pairedRestriction J x.val = 0 := by
  have hx : P.p.projectionOnto P.k.toSubmodule P.isCompl_k_p.symm x.val = 0 :=
    Submodule.projectionOnto_apply_right P.isCompl_k_p.symm (⟨x.val,x.property⟩ : P.k.toSubmodule)
  rw [pairedRestriction,LinearMap.comp_apply,hx,map_zero]

def pairedCovector : Dual ℂ (ℂ ⊗[ℝ] g₀) :=
  ∑ i ∈ I, ((b₀).coord (e i,i)).comp (pairedRestriction J)

theorem pairedCovector_compact (x : P.k) : pairedCovector J e I x.val = 0 := by
  simp only [pairedCovector,LinearMap.sum_apply,LinearMap.comp_apply,pairedRestriction_right,
    map_zero,Finset.sum_const_zero]

theorem pairedCovector_matrix (a : Fin n) (i : Fin c) :
    pairedCovector J e I (J ((b₀) (a,i))).val = if i ∈ I ∧ e i = a then 1 else 0 := by
  simp only [pairedCovector,LinearMap.sum_apply,LinearMap.comp_apply,pairedRestriction_left]
  by_cases hi : i ∈ I
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hi,Basis.coord_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
    · intro k _ hk
      simp [Basis.coord_apply,Finsupp.single_apply,hk,hk.symm]
  rw [if_neg (fun h ↦ hi h.1)]
  apply Finset.sum_eq_zero
  intro k hk
  have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
  simp [Basis.coord_apply,Finsupp.single_apply,hki,hki.symm]

end ClassicalFPP.SectionSeven.Axes
