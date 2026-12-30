import AlgebraicFPP.SphericalCoefficientGeneration
import AlgebraicFPP.SphericalMatrixTrace
import AlgebraicFPP.SphericalMatrixSigns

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
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


open scoped Matrix

/-- The skew description of the compact Lie algebra suffices for the
decomposition of the noncompact vectors and the adjoint trace identity. -/
theorem spherical_skew_signs
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hy : ∀ w, Matrix.trace (L (Y w)) = 0)
    (hdiag : ∀ v : Diagonal n, ∃ w, L (Y w) = scalarBlocks T (fun j ↦ (v.val j : ℂ)))
    (hm : ∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j)
    (hn : ∀ x y : I, ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ j, matrixAdjoint R L k (axis T (Equiv.swap x y j)) = axis T j)
    (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h₀ : ρ 0 = 0) (hneg : ∀ X, ρ (-X) = -ρ X) (hinv : Function.Involutive ρ)
    (hstar : ∀ X, ρ Xᴴ = (ρ X)ᴴ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (hr : ∀ Z : upperBlocks L, ∃ U : upperBlocks L, Γ.lie Z.val = U.val ∧
      ∀ j, blockCharacter L U.val j = conj (blockCharacter L Z.val j))
    (he : ∀ σ (Z : upperBlocks L) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (blockCharacter L Z.val) * (F σ).value x)
    (hd : d = (Fintype.card T : ℝ)^2)
    (hf : ∀ σ i, Falls σ i →
      HasBlockFunctional (F (exchange σ i)) τ ((blockCharacter L).comp Y) i (upperBlocks L)
        (fun U ↦ normalizedExponent d ν σ (blockCharacter L U.val)))
    (hinner : ∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full))
    (hsub : J.obj.IsSubquotient (V σ₀))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      (∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r) ∧
      ∀ i : Fin n, d < ν i.castSucc - ν i.succ →
        ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        ∃ v : τ.isotypic (inCoordinates R J).coaction,
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  obtain ⟨t⟩ := matrix_trace_coordinates L ρ h₀ hneg hinv hK hstar
  refine spherical_matrix_signs Γ K hΓ L V F Y hY hy hdiag hm hn t
    (fun w ↦ matrix_splitting_lift L ρ h₀ hneg hinv hK R (Y w))
    hr he hd hf ?_ hsub hs H hH hν hw
  intro v f hv w
  have he₀ := he σ₀
  rw [hd] at he₀
  exact coefficient_cyclic L ρ h₀ hneg hinv hK (F σ₀) hinner he₀ Y hY hν v f hv w

/-- Every skew matrix comes from the differential of the compact group. -/
theorem skew_inclusion (L : l ≃ₗ⁅ℂ⁆ (Full)) (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (X : Full) (hX : Skew ρ X) : ∃ D, L (P.inclusion D) = X := by
  have hm : L.symm X ∈ P.inclusion.range := (hK _).mpr (by rwa [L.apply_symm_apply])
  obtain ⟨D,hD⟩ := hm
  exact ⟨D, (congrArg L hD).trans (L.apply_symm_apply X)⟩

end SectionNine
end ClassicalFPP
