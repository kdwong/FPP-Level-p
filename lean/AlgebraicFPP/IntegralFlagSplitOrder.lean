import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalMissingShort
import AlgebraicFPP.IntegralFlagFrame
import AlgebraicFPP.IntegralFlagIntegrals
import AlgebraicFPP.IntegralFlagCentre

/-! When the two rows have equal dimension, the block ordering has no one-axis restricted root. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes


theorem block_bijective (R : IntegralDatum) (hd : R.d = 0) :
    Function.Bijective R.blockAt := by
  have hr := R.no_planes_of_split hd
  refine (Fintype.bijective_iff_surjective_and_card R.blockAt).mpr ⟨?_,?_⟩
  · intro j
    obtain ⟨i|a,rfl⟩ := R.slot.surjective j
    · exact ⟨_,R.blockAt_real i⟩
    · exact ⟨_,R.blockAt_plus a⟩
  · simp [IntegralDatum.c,IntegralDatum.blockNumber,hr]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

theorem grouped_equiv {c s : ℕ} (M : SplitMatrices P c J)
    (p : Fin c → Fin s) (hp : Function.Bijective p) (i : Fin c) :
    (M.grouped p).axis (p i) = M.axis i := by
  rw [M.grouped_axis,Finset.sum_eq_single i,if_pos rfl]
  · exact fun j _ h ↦ if_neg (hp.1.ne h)
  · simp

#print axioms block_bijective
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
