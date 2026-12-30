import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianSphericalRow
import AlgebraicFPP.ComplexFactorSymmetry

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

  {n : ℕ} {ν : Fin (n+1) → ℝ}

namespace SectionNine
open RationalComodule SectionFour ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Negation of every ordered list in (25), with multiplicities,
before the restoration of the angular or sign character. -/
theorem IsSphericalRow.reversal
    [FiniteDimensional ℂ l] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {Γ : PairConjugation P} {J : HC.{0} R.pair}
    {κ : FactorKind} (h : IsSphericalRow R Γ J ν κ)
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (hJ : Simple J) (v : J.obj.V) (hs : ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hv : H.toForm v v ≠ 0) (hν : Antitone ν) :
    ∀ i, ν i.rev = -ν i := by
  have hf : ∃ w : J.obj.V, w ≠ 0 ∧ ∀ k, J.obj.compactAction k w = w :=
    ⟨v,by rintro rfl; simp at hv,hs⟩
  cases κ with
  | real =>
    obtain ⟨L,hK,haxis,hinner,hχ⟩ := h
    exact hermitian_parameter L Γ K hΓ haxis orthogonalAdjoint Matrix.trace_transpose
      hK ν Matrix.transpose_transpose (fun _ ↦ rfl)
      hinner (real_center (P := P) L hK) hJ hχ hf H hH hν
  | quaternionic =>
    obtain ⟨L,hK,haxis,hinner,hχ⟩ := h
    exact hermitian_parameter L Γ K hΓ haxis symplecticAdjoint symplecticAdjoint_trace
      hK ν symplecticAdjoint_involutive (fun X ↦ (Matrix.adjugate_conjTranspose X).symm)
      hinner (quaternionic_center (P := P) L hK) hJ hχ hf H hH hν
  | complex a =>
    obtain ⟨j,hc,hk,hχ⟩ := h
    have ho : Antitone (fun i ↦ ν i / 2) := fun _ _ hij ↦
      div_le_div_of_nonneg_right (hν hij) (by norm_num)
    have hi := ComplexFactor.symmetric_parameter (n+1) Γ j hc hk J H v hv hs
      (lowerCartanProjection (n+1)) (lowerCartanProjection_spec (n+1))
      (fun i ↦ ν i / 2) ho hχ
    intro i
    have hh := hi i
    change ν i.rev / 2 = -(ν i / 2) at hh
    linarith

end SectionNine
end ClassicalFPP
