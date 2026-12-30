import AlgebraicFPP.SphericalQuaternionicSigns
import AlgebraicFPP.SphericalSimpleSubquotient
import AlgebraicFPP.SphericalQuaternionicCenter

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


/-- In the quaternionic case the infinitesimal character determines the
spherical constituent. The neighboring compact type detects a gap
larger than four in the ordered parameter. -/
theorem spherical_quaternionic_character_signs
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hW : ∀ X : Full, (∃ w, L (Y w) = X) ↔
      X.trace = 0 ∧ ∀ j k, Matrix.adjugate (entry X j k) = entry X k j)
    (hm : ∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j)
    (hrot : ∀ i j, Γ.lie (L.symm (planeRotation T i j)) = L.symm (planeRotation T i j))
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew Matrix.adjugate (L Z))
    (haxis : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
    (he : ∀ σ (Z : upperBlocks L) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent (Fintype.card (Fin 4)) ν σ (blockCharacter L Z.val) * (F σ).value x)
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hJ : Simple J)
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter (V σ₀).lieAction χ)
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction χ)
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν (Fintype.card (Fin 4) : ℝ),
      (∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r) ∧
      ∀ i : Fin n, (Fintype.card (Fin 4) : ℝ) < ν i.castSucc - ν i.succ →
        ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        ∃ v : τ.isotypic (inCoordinates R J).coaction,
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints K.complexPoints K.regular K.separating
  have hc := quaternionic_center (P := P) L hK ha
  have hsub := (F σ₀).subquotient_of_character ha hc J hJ hχ hχJ hs
  exact spherical_quaternionic_signs Γ K hΓ L V F Y hY hW hm hrot hK haxis he hinner hsub hs H hH hν hw

end SectionNine
end ClassicalFPP
