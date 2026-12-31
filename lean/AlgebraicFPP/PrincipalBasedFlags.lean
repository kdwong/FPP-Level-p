import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMatrixChambers
import AlgebraicFPP.PrincipalInitialFlag

/-! Associated parabolics with a prescribed initial split induction. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 250000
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

variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)

variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hp : P.AdjointDefinedOverReal) [(splitLevi P (F.H a.val)).Presentation]

include hs ho K hp in
theorem based_chambers :
    ∃ D : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r,
      (∀ b, IsFlag P (u) (F.H b.val) (D.flag b)) ∧
      (∀ b x, (D.split b).projection x = (F.dualAxes a hs ho).coordinates x.val) ∧
      D.flag a = splitInduction P (F.H a.val) K hp (F.real _) (F.split _) := by
  let N₀ := splitInduction P (F.H a.val) K hp (F.real _) (F.split _)
  have one (b : Grade r) :
      ∃ N : NormalizedData P.pairCoordinates (splitLevi P (F.H a.val)),
        IsFlag P (u) (F.H b.val) N ∧ (b = a → N = N₀) := by
    by_cases e : b = a
    · subst b
      exact ⟨N₀,initial_flag P _ K hp (F.real _) (F.split _),fun _ ↦ rfl⟩
    obtain ⟨N,hN⟩ := F.flag K hp a b
    exact ⟨N,hN,fun h ↦ (e h).elim⟩
  choose N hN hb using one
  exact ⟨⟨N,fun b ↦ (hN b).splitData (F.dualAxes a hs ho),
    fun b c ↦ (hN b).compact.trans (hN c).compact.symm,
    fun b ↦ (hN b).meets⟩,hN,fun _ _ ↦ rfl,hb a rfl⟩

#print axioms based_chambers
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
