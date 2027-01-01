import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagIntegrals

/-! Regularity and compact comparison for the continuous characters of §6. -/
noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable {R : IntegralDatum} {F : SplitMatrices P R.blockNumber J}
local notation "Idx" => Fin R.blockNumber


open SectionFour SectionSeven

variable [P.pairCoordinates.Presentation] {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {N : GKCoordinates B m} [N.Presentation] {Z : Representations.{0} N}
  {D : PlaneFlags P N (Fin R.blockNumber → ℂ) R.blockNumber}
  (L : F.BlockIntegrals (R := R) (D.seriesEvaluation Z))
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" I:arg => R.lineDirection R.scalarCoordinates I
local notation "par" I:arg => SignedOrder.line R.exponents (R.movingBlocks I)
open PlaneFlags

theorem BlockIntegrals.on_ray (I : Finset (Fin R.f)) :
    F.OnCoroots 1 (par I) (D.onLine Z (ν) (ξ I) L.family) (D.eval Z (ν) (ξ I)) where
  regular := by
    intro t a b hp β hβ ha hb
    obtain ⟨c, hc, he⟩ := hβ.coroot_positive_factor ha
    change 0 ≤ (affineParameter (ν) (ξ I) t (fun i ↦ (blockCoroot R β i:ℂ))).re
    rw [affineParameter,← R.determinant_ray I t,he,Complex.ofReal_re]
    exact mul_nonneg hc.le (hp β hβ ha hb)
  same := by
    intro t u a b ht hu he
    apply L.same (affineParameter (ν) (ξ I) t) (affineParameter (ν) (ξ I) u) a b ht hu
    intro β hβ ha hb
    obtain ⟨c, hc, hv⟩ := hβ.coroot_positive_factor ha
    rw [affineParameter,affineParameter,← R.determinant_ray I t,← R.determinant_ray I u,
      hv,hv,he _ hβ ha hb]

#print axioms BlockIntegrals.on_ray
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
