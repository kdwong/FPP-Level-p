import AlgebraicFPP.SphericalQuaternionicRowSigns
import AlgebraicFPP.SphericalIndexComparison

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
variable (F : Factor)
local notation "Full" => Matrix (Fin (F.n+1) × T) (Fin (F.n+1) × T) ℂ

variable {B k : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing k] [LieAlgebra ℂ k]
    {P₀ : GKCoordinates (ℂ ⊗[ℝ] B) k} {R₀ : P₀.Presentation}
    {Γ₀ : PairConjugation P₀} {Z : HC.{0} R₀.pair} {θ : CompactType B}

/-- The negative-index inequality of Proposition 9.2 for a quaternionic
residual factor. The invariant form of the spherical factor is normalized
to be nonnegative on its fixed line. -/
theorem IndexComparison.quaternionic_factor
    {B₀ : (inCoordinates (P := P₀) R₀ Z).InvariantHermitianForm Γ₀}
    (hF : F.kind = .quaternionic)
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
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction (sphericalCharacter L F.ν))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate)
    (hpos : ∀ u ∈ (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        0 ≤ (H.toForm u u).re)
    (hv : ∀ r, NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) r →
      NegativeIndexAtLeast B₀.toForm Z.obj.compactAction (R₀.action θ.action) r) :
    IndexComparison R₀ Z B₀ θ F := by
  obtain ⟨M,⟨c,_,he⟩,_⟩ := spherical_quaternionic_row_signs Γ K hΓ L Y hY hW hrot hK haxis
    hinner hJ hχJ hs H hH F.order
  exact .of_spherical F (by norm_num [hF, FactorKind.dimension]) M H he hpos hv

end SectionNine
end ClassicalFPP
