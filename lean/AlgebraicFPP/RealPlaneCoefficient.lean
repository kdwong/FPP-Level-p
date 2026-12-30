import SharedGK.Modules.Basic
import AlgebraicFPP.RealEqualDegrees
import AlgebraicFPP.PlaneEvaluatedSeries
import AlgebraicFPP.RealPlaneTensorInduction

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




open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

open RealPlane PlaneSigns
open Langlands.LinearAlgebraicGroups

/-- The two descriptions of the real planes. At degree one one may
keep the ordinary series of the two real characters, or use the
discrete-plane realization after separating its two limits. -/
def IsStandardPlaneSubquotient (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (X : GK.{0} R.pair) : Prop :=
  M.IsInducedPlaneSubquotient (R := R) ℓ X ∨ M.IsPlaneTensorSubquotient (R := R) ℓ X

/-- In either description the paired characters give both orientation
classes in the standard module before taking the indicated subquotient. -/
theorem IsStandardPlaneSubquotient.orientations {N : ℕ} {μ : Fin N → ℕ}
    (M : Matrices D (m+1) false) (hN : N = 2*(m+1) + false.toNat)
    (hle : m+1 ≤ N) (hm : Admissible N μ)
    (u : Fin (N - column μ 2) → ℝ)
    (he : residualExponents μ u 0 = residualExponents μ u 1)
    {X : GK.{0} R.pair}
    (h : M.IsStandardPlaneSubquotient (R := R) (restrictRow hle μ) X) :
    M.IsAllPlaneSubquotient (R := R) (restrictRow hle μ) X := by
  obtain ⟨e,_,hh,_⟩ := real_paired_planes hm (by simpa using hN : N = 2*(m+1)) hle he
  have hp (i) : 0 < restrictRow hle μ i := (hh i) ▸ (e i).property
  exact h.elim (fun p ↦ p.all_signs hp) (fun p ↦ p.all_signs hp)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
