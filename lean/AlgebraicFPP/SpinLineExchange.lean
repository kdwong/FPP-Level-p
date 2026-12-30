import AlgebraicFPP.SpinPointwiseLine
import AlgebraicFPP.SpinLineCriterion

/-! From the ordinary comparison operators to the Hermitian criterion on the spin line. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)
  (ν ξ : Dual ℂ a)

variable (hP : P.AdjointDefinedOverReal) (ζ : Dual ℂ (ℂ ⊗[ℝ] g₀))

/-- The ordinary comparison at generic parameters suffices for
the selected spin line, with no global assertion about other modules. -/
theorem spinLineCriterion_of_exchange
    (hd : d ≤ 1) (hI : I.Nonempty)
    (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
    (hν : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν (S.projection U)).im = 0)
    (hz : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v, Z.action (N.parabolicData.projection U) v = z • v)
    {h : CartanEquivariant P} (he : N.HasRegularExchange Z S h Y hy hq) :
    SpinLineCriterion N Z K S ν ξ hP ζ d I μ allowed := by
  intro _ hinter hproj hr hk hζ hZ _ J hs hsub ho R
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  exact OrdinarySpinRows.hermitianCriterionOnLine N Z K S ν ξ J hP Y hy hq hinter hproj
    hl hν ζ hr hζ hz he hs hsub ho hk hZ hd hI R

end ClassicalFPP.SectionSeven
