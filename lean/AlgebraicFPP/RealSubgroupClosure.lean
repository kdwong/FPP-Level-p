import AlgebraicFPP.CompactRealization
import ClassicalFPP.CompactPointZariskiClosure
import SharedGK.Modules.Basic

/-! Real subgroup closures and the complexified coordinate restriction. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open Langlands.ReductiveGroups
variable (S : Subgroup (WithConv (A →ₐ[ℝ] ℝ)))

/-- The real coordinate algebra of the Zariski closure of the subgroup. -/
abbrev realCoordinate :=
  A ⧸ (rationalSubgroupVanishingHopfIdeal S).toIdeal

abbrev realRestriction : A →ₐc[ℝ] realCoordinate S :=
  Bialgebra.Quotient.mkBialgHom (R := ℝ) (rationalSubgroupVanishingHopfIdeal S).toIdeal

abbrev restriction : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] realCoordinate S) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (realRestriction S)

theorem real_surjective : Function.Surjective (realRestriction S) :=
  Ideal.Quotient.mkₐ_surjective ℝ _

theorem surjective : Function.Surjective (restriction S) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩
  | tmul z a =>
    obtain ⟨a,rfl⟩ := real_surjective S a
    exact ⟨z ⊗ₜ[ℝ] a,rfl⟩

abbrev point (p : S) : realCoordinate S →ₐ[ℝ] ℝ := rationalSubgroupClosureEvaluation S p

theorem point_restrict (p : S) (a : A) :
    point S p (realRestriction S a) = p.val.ofConv a :=
  congrArg (fun f : A →ₐ[ℝ] ℝ ↦ f a) (rationalSubgroupClosureEvaluation_comp S p)

theorem complex_restrict (p : S) (a : ℂ ⊗[ℝ] A) :
    complexPoint (realCoordinate S) (point S p) (restriction S a) =
      complexPoint A p.val.ofConv a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul z a =>
    change complexPoint _ _ (z ⊗ₜ[ℝ] realRestriction S a) = _
    rw [complexPoint_tmul,complexPoint_tmul,point_restrict]

theorem separating :
    SeparatingPointFamily (fun p : S ↦ complexPoint (realCoordinate S) (point S p)) := by
  apply (complexPointFamily_separating_iff (point S)).mpr
  intro a b h
  obtain ⟨c,hc⟩ := real_surjective S (a - b)
  apply sub_eq_zero.mp
  rw [← hc]
  change Ideal.Quotient.mk (rationalSubgroupVanishingHopfIdeal S).toIdeal c = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change c ∈ rationalSubgroupVanishingIdeal S
  rw [mem_rationalSubgroupVanishingIdeal]
  intro p
  rw [← point_restrict S p,hc,map_sub,h p,sub_self]

theorem restriction_eq_zero (a : ℂ ⊗[ℝ] A) :
    restriction S a = 0 ↔ ∀ p : S, complexPoint A p.val.ofConv a = 0 := by
  constructor
  · intro h p
    rw [← complex_restrict S p,h,map_zero]
  intro h
  exact separating S _ _ fun p ↦ (complex_restrict S p a).trans ((h p).trans (map_zero _).symm)

end ClassicalFPP.CompactFactor
