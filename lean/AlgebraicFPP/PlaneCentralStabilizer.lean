import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNegativeCentral
import AlgebraicFPP.PlaneStabilizerAction
import ClassicalFPP.SectionSevenTwists

/-! The half-turn in a possibly disconnected centralizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H


open WithConv

theorem central_point_at_stabilizer [ρ : P.pairCoordinates.Presentation]
    (hk : ∀ e : C, e*e = e → e = 0 ∨ e = 1)
    (H : G) (z : (C) →ₐ[ℂ] ℂ) (hz : ∀ Y, atPoint z P.adjoint Y = Y) :
    ∃ c : (B H) →ₐ[ℂ] ℂ, c.comp (u H).toAlgHom = z ∧
      (∀ q, toConv c * q = q * toConv c) ∧ ∀ X, atPoint c (M H).adjoint X = X := by
  let r := rationalStabilizerRestriction P.adjoint H
  have hs : Function.Surjective r := rationalStabilizerRestriction_surjective _ _
  have he := (rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint H z).mpr (hz H)
  rw [←rationalStabilizerRestriction_kernel] at he
  let c := r.toAlgHom.liftOfSurjective hs z he
  have hc : c.comp r.toAlgHom = z := AlgHom.liftOfSurjective_comp _ hs _ he
  refine ⟨c,hc,central_under_restriction r hs ?_,?_⟩
  · rw [hc]
    letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (C)) :=
      Module.Finite.of_surjective P.compactTangentEquiv.toLinearMap P.compactTangentEquiv.surjective
    apply RationalComodule.central_of_tangent ρ.separates hk
    intro T
    apply P.injective_inclusion
    have ht := P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket
      P.adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := G)) (toConv z) T
    exact ht.symm.trans (hz _)
  intro X
  apply Subtype.ext
  rw [value_at_stabilizer]
  exact (congrArg (fun k ↦ atPoint k P.adjoint X.val) hc).trans (hz _)

#print axioms central_point_at_stabilizer
end ClassicalFPP.OrdinaryGrading
