import SharedGK.Modules.Basic
import AlgebraicFPP.SpinAxisAction
import AlgebraicFPP.ConnectedScalarPoint

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2300
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {I A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {B : Basis I ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate I

namespace SpinTorus
variable (R : SpinTorus D B)

/-- The parity of a single occurring compact highest weight suffices.
An odd coordinate produces a negative eigenvector and hence genuineness
of the irreducible module. -/
theorem integral_or_genuine (hk : ∀ x : (A), x*x = x → x = 0 ∨ x = 1)
    (hz : Nonempty I → ∀ Y, atPoint R.z P.adjoint Y = Y)
    {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (hi : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    (∃ m : I → ℤ, ∀ i, χ (B i) = (m i : ℂ)) ∨ R.Genuine X := by
  obtain ⟨v,hv,hw,_⟩ := hχ
  obtain ⟨m,hm,he⟩ := R.on_weight μ.action hv (fun i ↦ χ (B i)) (fun i ↦ hw (B i))
  by_cases ha : ∀ i, Even (m i)
  · choose u hu using ha
    left
    refine ⟨u,fun i ↦ ?_⟩
    have h := hm i
    rw [hu,Int.cast_add,← two_mul] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  obtain ⟨i,hodd⟩ := not_forall.mp ha
  have hv' := he i
  rw [(Int.not_even_iff_odd.mp hodd).neg_one_zpow,neg_one_smul] at hv'
  let Y := ABPTV.inCoordinates ρP X
  letI := μ.action
  letI := Y.coaction
  obtain ⟨f,hf⟩ := ho
  have hf' : f.toLinearMap v ≠ 0 := fun e ↦ hv
    (simple_hom_injective μ.action Y.coaction μ.simple.2 f hf (e.trans (map_zero _).symm))
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hneg : atPoint R.z Y.coaction (f.toLinearMap v) = (-1 : ℂ) • f.toLinearMap v := by
    rw [atPoint_natural R.z f.toLinearMap f.map_coact,hv',map_neg,neg_one_smul]
  right
  intro w
  exact (Y.scalar_of_adjoint_fixed hk hi R.z (hz ⟨i⟩) (-1) _ hf' hneg w).trans
    (neg_one_smul ℂ w)

end SpinTorus
end ClassicalFPP.SectionSeven
