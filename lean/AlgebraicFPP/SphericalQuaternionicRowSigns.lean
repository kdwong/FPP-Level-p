import AlgebraicFPP.SphericalHermitianParameter
import AlgebraicFPP.SphericalQuaternionicOrderedSigns
import AlgebraicFPP.SphericalOrderedCharacter

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open RationalComodule SectionTen WithConv
local notation "σ₀" => Equiv.refl (Fin (n+1))
open CompactMultiplicity
open scoped ComplexConjugate
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
open SectionFour SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

open ActiveBlock CompactInduction
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "T" => Fin 2
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ



/-- The first-level sign obstruction for a simple spherical quaternionic
module with the indicated infinitesimal character. -/
theorem spherical_quaternionic_row_signs
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hW : ∀ X : Full, (∃ w, L (Y w) = X) ↔
      X.trace = 0 ∧ ∀ j k, Matrix.adjugate (entry X j k) = entry X k j)
    (hrot : ∀ i j, Γ.lie (L.symm (planeRotation T i j)) = L.symm (planeRotation T i j))
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew Matrix.adjugate (L Z))
    (haxis : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hJ : Simple J)
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction (sphericalCharacter L ν))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν (Fintype.card (Fin 4) : ℝ),
      (∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r) ∧
      ∀ i : Fin n, (Fintype.card (Fin 4) : ℝ) < ν i.castSucc - ν i.succ →
        ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        ∃ v : τ.isotypic (inCoordinates R J).coaction,
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  have hw := hermitian_parameter L Γ K hΓ haxis symplecticAdjoint symplecticAdjoint_trace
    hK ν symplecticAdjoint_involutive (fun X ↦ (Matrix.adjugate_conjTranspose X).symm)
    hinner (quaternionic_center (P := P) L hK) hJ hχJ hs H hH hν
  have hχ := orderedSeries_character L Γ K hΓ haxis symplecticAdjoint symplecticAdjoint_trace
    hK ν symplecticAdjoint_involutive hinner
  exact spherical_quaternionic_ordered_signs Γ K hΓ L Y hY hW hrot hK haxis
    hinner hJ hχ hχJ hs H hH hν hw

end SectionNine
end ClassicalFPP
