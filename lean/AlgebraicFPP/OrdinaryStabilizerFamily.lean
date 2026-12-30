import AlgebraicFPP.OrdinaryStabilizer

/-! The compact stabilizer in group and coordinate realizations. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ABPTV SectionNine.CompactInduction WithConv Langlands.HarishChandra
open Langlands.LinearAlgebraicGroups

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
  (R : P.pairCoordinates.Presentation)
local notation "G" => ℂ ⊗[ℝ] g
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H

/-- The full stabilizer in the group acting on Harish-Chandra modules. -/
def stabilizerGroup : Subgroup R.K where
  carrier := {k | R.pair.adjoint k H = H}
  one_mem' := by simp
  mul_mem' := by
    intro k l hk hl
    change R.pair.adjoint k H = H at hk
    change R.pair.adjoint l H = H at hl
    change R.pair.adjoint (k*l) H = H
    rw [map_mul,Module.End.mul_apply,hl,hk]
  inv_mem' := by
    intro k hk
    change R.pair.adjoint k H = H at hk
    change R.pair.adjoint k⁻¹ H = H
    calc
      _ = R.pair.adjoint k⁻¹ (R.pair.adjoint k H) := by rw [hk]
      _ = H := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

def stabilizerImage (p : (B) →ₐ[ℂ] ℂ) : R.K := inducedCompactMap (u) R (toConv p)

theorem stabilizerImage_eval (p : (B) →ₐ[ℂ] ℂ) (f : ℂ ⊗[ℝ] A) :
    p ((u) f) = R.point (stabilizerImage P H R p) f :=
  inducedCompactMap_eval (u) R p f

theorem stabilizerImage_mem (p : (B) →ₐ[ℂ] ℂ) :
    stabilizerImage P H R p ∈ stabilizerGroup P H R :=
  stabilizer_action P H R (toConv p)

theorem stabilizer_membership (k : R.K) :
    (∃ a : WithConv ((B) →ₐ[ℂ] ℂ), stabilizerImage P H R a.ofConv = k) ↔
      k ∈ stabilizerGroup P H R :=
  adjoint_stabilizer_points R H k

theorem stabilizer_tangent_family {ι : Type} (Y : ι → G)
    (hk : ∀ i, Y i ∈ P.k) (hz : ∀ i, ⁅H,Y i⁆ = 0) :
    ∃ d : ι → AlgebraicGroupLieAlgebra ℂ (B), ∀ i,
      P.pairCoordinates.inclusion (coordinateTangentMap (u) (d i)) = Y i := by
  have he (i : ι) : ∃ D : AlgebraicGroupLieAlgebra ℂ (B),
      P.pairCoordinates.inclusion (coordinateTangentMap (u) D) = Y i := by
    obtain ⟨D,hD⟩ := stabilizer_tangent P H ⟨Y i,hk i⟩ (hz i)
    exact ⟨D,hD⟩
  choose d hd using he
  exact ⟨d,hd⟩

end ClassicalFPP.OrdinaryGrading
