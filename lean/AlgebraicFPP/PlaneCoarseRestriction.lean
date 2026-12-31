import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitMatrices
import ClassicalFPP.SectionTenSubgroup
import AlgebraicFPP.PlaneFlags

/-! The restriction from a coarse compact Levi to the compact Levi of the planes. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)


theorem restriction (z : Fin r → ℝ) :
    ∃ f : rationalStabilizerCoordinate P.adjoint (F.H z) →ₐc[ℂ] (B),
      f.comp (rationalStabilizerRestriction P.adjoint (F.H z)) = (u) := by
  refine SectionTen.bialgebra_factor _ (rationalStabilizerRestriction_surjective P.adjoint (F.H z)) (u) ?_
  rw [rationalStabilizerRestriction_kernel]
  intro b hb
  change (u) b = 0
  apply stabilizer_separates P (F.H a.val)
  intro k
  rw [map_zero]
  have hk := F.fixed (x := a.val) (y := z) (k.comp (u).toAlgHom) (stabilizer_point P (F.H a.val) k)
    (fun _ _ h ↦ congrArg (eigenvalue z) (grade_injective a h))
  exact ((rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint (F.H z) _).mpr hk) hb

#print axioms restriction
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
