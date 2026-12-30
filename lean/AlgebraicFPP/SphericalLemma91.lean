import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalRealRowSigns
import AlgebraicFPP.SphericalQuaternionicRowSigns
import AlgebraicFPP.SphericalFixedPositivity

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
  {n : ℕ} {ν : Fin (n+1) → ℝ} {τ : CompactType A}

namespace SectionNine
open Descent


open RationalComodule SectionTen WithConv
open CompactMultiplicity
open scoped ComplexConjugate
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
open SectionFour SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

open ActiveBlock CompactInduction
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

section
local notation "T" => Fin 1
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- Lemma 9.1 for the real general linear group. We work in
matrix coordinates for the real pair. The highest exponent comes
first. Positivity on one spherical vector fixes the sign of the form. -/
theorem lemma91_real
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hW : ∀ X : Full, (∃ w, L (Y w) = X) ↔
      X.trace = 0 ∧ ∀ j k, Matrix.transpose (entry X j k) = entry X k j)
    (hrot : ∀ i j, Γ.lie (L.symm (planeRotation T i j)) = L.symm (planeRotation T i j))
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew Matrix.transpose (L Z))
    (haxis : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hJ : Simple J)
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction (sphericalCharacter L ν))
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate)
    (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (hν : Antitone ν) (i : Fin n) (hi : 1 < ν i.castSucc - ν i.succ) :
    ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0 := by
  have hv : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v := by
    obtain ⟨v,hfix,hpos⟩ := hs
    exact ⟨v,by rintro rfl; simp at hpos,hfix⟩
  have hp := spherical_fixed_nonneg L Γ K hΓ haxis orthogonalAdjoint Matrix.trace_transpose
    hK ν Matrix.transpose_transpose hinner (real_center (P := P) L hK) hJ hχJ H hs
  obtain ⟨_,_,h⟩ := spherical_real_row_signs Γ K hΓ L Y hY hW hrot hK haxis
    hinner hJ hχJ hv H hH hν
  obtain ⟨u,v,huv⟩ := h i (by simpa using hi)
  exact ⟨v.val,v.property,neg_of_mul_neg_right huv (hp u.val u.property)⟩

end

section
local notation "T" => Fin 2
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- Lemma 9.1 for the quaternionic general linear group. We work in
matrix coordinates for the real pair. The highest exponent comes
first. Positivity on one spherical vector fixes the sign of the form. -/
theorem lemma91_quaternionic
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
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate)
    (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (hν : Antitone ν) (i : Fin n) (hi : 4 < ν i.castSucc - ν i.succ) :
    ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0 := by
  have hv : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v := by
    obtain ⟨v,hfix,hpos⟩ := hs
    exact ⟨v,by rintro rfl; simp at hpos,hfix⟩
  have hp := spherical_fixed_nonneg L Γ K hΓ haxis symplecticAdjoint symplecticAdjoint_trace
    hK ν symplecticAdjoint_involutive hinner (quaternionic_center (P := P) L hK) hJ hχJ H hs
  obtain ⟨_,_,h⟩ := spherical_quaternionic_row_signs Γ K hΓ L Y hY hW hrot hK haxis
    hinner hJ hχJ hv H hH hν
  obtain ⟨u,v,huv⟩ := h i (by simpa using hi)
  exact ⟨v.val,v.property,neg_of_mul_neg_right huv (hp u.val u.property)⟩

end

end SectionNine
end ClassicalFPP
