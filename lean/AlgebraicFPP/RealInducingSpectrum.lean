import SharedGK.Modules.Basic
import AlgebraicFPP.RealSelected
import AlgebraicFPP.RealDiagonalSpectrum
import AlgebraicFPP.AngularInducingParameter

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal) (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha))

/-- The spectral assertion for a lowest-type realization at the angular
parabolic. In the scalar case the character is the ambient one. -/
def HasInducingSpectrum (u : Fin (N - column μ 2) → ℝ) : Prop := by
  classical
  letI := ambientPresentation P ha
  exact ∃ ξ : Module.Dual ℂ C.fullCartan.h,
    C.HasSpectrum hN hm u ξ ∧
    if hp : ∃ i, 1 < planeRow hN μ i then
      let Q := C.parabolic hD hn (planeRow_antitone hN hm) hp
      letI := restrictedPresentation Q (K.reductiveLevis hP Q)
      let T := (C.chambers hD hn (planeRow_antitone hN hm) hp).bottom hD hk hP
      T.IsInducingParameter X (weight C.q (planeRow hN μ)) ξ
    else
      HasInfinitesimalCharacter X.obj.lieAction (C.fullCartan.centralCharacter ξ)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
