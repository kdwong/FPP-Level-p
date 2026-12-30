import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import ClassicalFPP.ParabolicCompactGrading
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.RationalStabilizerTangent

/-! The Lie algebra of the compact Levi is the centralizer of the grading. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => (Q.grading : 𝔤)

theorem stabilizer_compact_kernel :
    RingHom.ker Q.restriction.toAlgHom.toRingHom =
      rationalStabilizerIdeal P.adjoint.coact H := by
  have hk := Q.restriction_kernel
  exact hk

theorem lift_stabilizer_tangent (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hz : LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D) (P.adjoint.coact H) = 0) :
    ∃ E : AlgebraicGroupLieAlgebra ℂ B, coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := B) Q.restriction E = D := by
  exact exists_rationalStabilizer_tangent_lift (A := ℂ ⊗[ℝ] A) (B := B) (V := 𝔤)
    Q.restriction Q.restriction_surjective P.adjoint.coact H (stabilizer_compact_kernel Q) D hz

theorem compact_stabilizer_tangent (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    (∃ E, Q.compactInclusion E = D) ↔ ⁅P.inclusion D,H⁆ = 0 := by
  constructor
  · rintro ⟨E,rfl⟩
    have h1 : tangentFunctional B E 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (E.val 1) = 0
      rw [E.val.map_one_eq_zero, map_zero]
    have h := Q.ambient_adjoint_differential E H
    change LinearMap.tensorComponent (tangentFunctional B E)
      (Q.ambientPair.adjoint.coact H) = ⁅Q.ambientPair.inclusion E,H⁆ at h
    rw [Q.compactLevi_fixes_grading, LinearMap.tensorComponent_tmul, h1, zero_smul,
      Q.ambient_inclusion] at h
    exact h.symm
  intro h
  have hz : LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D) (P.adjoint.coact H) = 0 :=
    (P.adjoint_differential D H).trans h
  obtain ⟨E,hE⟩ := lift_stabilizer_tangent Q D hz
  refine ⟨E, ?_⟩
  apply tangentFunctional_injective
  rw [Q.compact_differential]
  exact (coordinateTangentMap_functional (A := ℂ ⊗[ℝ] A) (B := B) Q.restriction E).symm.trans
    (congrArg (tangentFunctional (ℂ ⊗[ℝ] A)) hE)

end ClassicalFPP.ABPTV
