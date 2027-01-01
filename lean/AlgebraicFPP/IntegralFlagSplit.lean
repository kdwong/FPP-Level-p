import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCoordinates

/-! Realization of the moving axes in each parabolic in the associated family. -/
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

namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] [P.pairCoordinates.Presentation]
    {M₀ : GKCoordinates B l} [M₀.Presentation]
    (N : NormalizedData P.pairCoordinates M₀)
    (S : SplitData N (Fin R.blockNumber → ℂ)) (a : Grade R.blockNumber)

theorem axis_real (i : Fin R.f) :
    ∃ Y : g, (1 : ℂ) ⊗ₜ[ℝ] Y = M.F.axis (R.slot (.inl i)) :=
  ABPTV.exists_real_lie_element _ (M.F.real _)

variable (h : ∀ x, S.projection x = (M.dual a).coordinates x.val)

def lineAxes (h : ∀ x, S.projection x = (M.dual a).coordinates x.val) : IntegralDatum.SplitAxes N S R.scalarCoordinates where
  incl := M.embed
  axis i := Classical.choose (M.axis_real i)
  noncompact i := by
    rw [Classical.choose_spec (M.axis_real i)]
    exact M.F.axis_anti _
  split i := by
    rw [Classical.choose_spec (M.axis_real i)]
    exact M.embed_block _
  orthogonal i j ne := by
    rw [Classical.choose_spec (M.axis_real i), M.embed_block,
      P.cartanHermitianForm_eq, show complexificationConjugation g (M.F.axis (R.slot (.inl i))) =
        M.F.axis (R.slot (.inl i)) from M.F.real _,
      P.complexificationTheta_neg (M.F.axis_anti _),map_neg,neg_neg]
    exact M.perpendicular _ _ (R.slot.injective.ne ne)
  projection x y := by
    rw [h]; exact M.orthogonal_project a x.val y

theorem vector (i : Fin R.f) :
    (M.lineAxes N S a h).vector i = M.F.axis (R.slot (.inl i)) :=
  Classical.choose_spec (M.axis_real i)

#print axioms vector
end BlockAxes
end ClassicalFPP.OrdinaryGrading
