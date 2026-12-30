import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneProjection
import AlgebraicFPP.PairedPlaneParameters

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
variable {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

open Rows
variable {J l : Type} [Group J] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair J l}

/-- The restriction formula for a standard module induced from planes.
The parameter of a degree-one plane denotes the two opposite real
characters of a single exponent. -/
def PlaneRestrictionFormula (M : Matrices D (m+1) false)
    (C : ReflectionPair R.pair Q) (Std : Multiset (ℕ × ℝ) → GK.{0} Q → Prop) : Prop :=
  ∀ (ℓ : Fin (m+1) → ℕ), (∀ i, 0 < ℓ i) → ∀ (v : Fin (m+1) → ℝ) (Y : GK.{0} Q),
    Std (planeBlockParameters ℓ v) Y → M.PairedStandardSeries (R := R) ℓ C Y

/-- The two parity lists may have repetitions. Pairing their positions
gives a single plane realization for the given standard quotient. -/
theorem PlaneRestrictionFormula.of_equal_lists {M : Matrices D (m+1) false}
    {C : ReflectionPair R.pair Q} {Std : Multiset (ℕ × ℝ) → GK.{0} Q → Prop}
    (h : M.PlaneRestrictionFormula (R := R) C Std)
    {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
    (hm : Admissible N μ) (hn : N = 2*(m+1)) (hle : m+1 ≤ N)
    {Y : GK.{0} Q} (hY : Std (realBlockParameters μ u) Y)
    (he : residualExponents μ u 0 = residualExponents μ u 1) :
    M.PairedStandardSeries (R := R) (restrictRow hle μ) C Y := by
  obtain ⟨hℓ,v,hv⟩ := paired_plane_parameters hm hn hle he
  rw [hv] at hY
  exact h _ hℓ v Y hY

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
