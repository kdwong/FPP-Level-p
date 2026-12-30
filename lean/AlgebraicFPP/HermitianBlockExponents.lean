import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalBlockReversal
import AlgebraicFPP.FibreExponentReversal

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

namespace SectionNine

/-- A spherical Hermitian factor with the given real list of exponents.
The lists may have repeated entries, including zero. -/
inductive HasHermitianRow {n : ℕ} (κ : FactorKind) (ν : Fin (n+1) → ℝ) : Prop where
  | mk {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
      [FiniteDimensional ℂ l] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
      {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {Γ : PairConjugation P}
      (R : P.Presentation) (K : CompactRealization A)
      (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
      (J : HC.{0} R.pair) (hs : Simple J)
      (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
      (hH : H.toForm.Nondegenerate)
      (v : J.obj.V) (hf : ∀ k, J.obj.compactAction k v = v) (hv : H.toForm v v ≠ 0)
      (hχ : IsSphericalRow R Γ J ν κ)

theorem HasHermitianRow.reversal {n : ℕ} {κ : FactorKind} {ν : Fin (n+1) → ℝ}
    (h : HasHermitianRow κ ν) (ho : Antitone ν) :
    ∀ i, ν i.rev = -ν i := by
  cases h with
  | mk R K hΓ J hs H hH v hf hv hχ =>
    exact hχ.reversal K hΓ hs v hf H hH hv ho

variable {I L : Type} [Fintype I] (a : I → L) (kind : L → FactorKind) (u : I → ℝ)

/-- The factor characters of Vogan's decomposition after removal of
the angular and sign characters. The indexing is by the original
coordinates of the representation. -/
def HasHermitianFactors : Prop :=
  ∀ k : Set.range a, ∃ (n : ℕ) (e : Fin (n+1) ≃ {i // a i = k.val}),
    Antitone (fun j ↦ u (e j).val) ∧ HasHermitianRow (kind k.val) (fun j ↦ u (e j).val)

/-- The symmetry of the lists immediately preceding equation (25).
It follows from the Hermiticity of the factors, even for a repeated
sign character and at singular parameters. -/
theorem HasHermitianFactors.symmetric (h : HasHermitianFactors a kind u) :
    SymmetricExponents a u := by
  apply SymmetricExponents.of_reversal
  intro k
  obtain ⟨n,e,ho,hr⟩ := h k
  exact ⟨n,e,hr.reversal ho⟩

end SectionNine
end ClassicalFPP
