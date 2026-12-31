import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSubcolumns
import AlgebraicFPP.PlaneColumnOrthogonal
import AlgebraicFPP.PlaneSpreadMatrix

/-! The assertion that the diagonal subgroup is trivial off the two rows. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)

open RationalComodule PlaneRotation CompactFactor ABPTV
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (d : TauCeti.Comodule ℂ B (J → ℂ))
    (hs : AlgebraicPointsSeparate B) (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
local notation "𝔟" => AlgebraicGroupLieAlgebra ℂ B
local notation "G" => WithConv (B →ₐ[ℂ] ℂ)

include hs hc in
theorem action_fixed (E : Matrix J J ℂ) (he : ∀ D, deriv d D * E = 0) (p : G) :
    array d p * E = E := by
  let t : TauCeti.Comodule ℂ B (J → ℂ) := TauCeti.Comodule.trivial
  have hd (D : 𝔟) : deriv t D = 0 := by
    apply (Matrix.toLin' (R := ℂ)).injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,deriv_apply,map_zero,LinearMap.zero_apply]
    change LinearMap.tensorComponent (tangentFunctional B D) (x ⊗ₜ[ℂ] (1 : B)) = 0
    have h₁ : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [LinearMap.tensorComponent_tmul,h₁,zero_smul]
  have hp : array t p = 1 := by
    apply (Matrix.toLin' (R := ℂ)).injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,array_apply,Matrix.toLin'_apply,Matrix.one_mulVec]
    change LinearMap.tensorComponent p.ofConv.toLinearMap (x ⊗ₜ[ℂ] (1 : B)) = _
    simp
  rw [intertwine t hs hc d E (fun D ↦ by rw [hd,he,Matrix.mul_zero]) p,hp,Matrix.mul_one]

include hs hc in
theorem restricted_action (hd : ∀ D, ∃ M, deriv d D = P.spread M) :
    ∃ a : TauCeti.Comodule ℂ B (ι → ℂ),
      (∀ D, deriv d D = P.spread (deriv a D)) ∧
      ∀ p, array d p = P.along (array a p) := by
  choose M hm using hd
  obtain ⟨a,ha⟩ := columns d hs hc P.E P.unitE M (fun D ↦ by rw [hm,P.spread_E])
  refine ⟨a,(fun D ↦ by rw [ha,hm]),fun p ↦ ?_⟩
  have he := intertwine a hs hc d P.E (fun D ↦ by rw [ha,hm,P.spread_E]) p
  have ht := intertwine a hs hc d P.T (fun D ↦ by rw [ha,hm,P.spread_T]) p
  have hf := action_fixed d hs hc (1-P.spread 1) (fun D ↦ by rw [hm,P.spread_complement]) p
  have h₁ : array d p * P.spread 1 = P.spread (array a p) := by
    rw [spread,Matrix.mul_one,Matrix.mul_one,Matrix.mul_add,←Matrix.mul_assoc,
      ←Matrix.mul_assoc (array d p),he,ht,spread]
  rw [Matrix.mul_sub,h₁,Matrix.mul_one] at hf
  rw [P.along_eq,add_comm]
  exact sub_eq_iff_eq_add.mp hf

#print axioms restricted_action
end PairedFrame
end ClassicalFPP.OrdinaryGrading
