import AlgebraicFPP.SphericalTracePowers
import AlgebraicFPP.SphericalRegularSection
import AlgebraicFPP.InvariantAdjoin
import AlgebraicFPP.RegularSection

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)
variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

open ABPTV

/-- For the orthogonal and symplectic compact actions, an invariant
homogeneous polynomial on the self-adjoint summand is the restriction
of a conjugation-invariant homogeneous polynomial of the same degree. -/
theorem invariant_extension [Nonempty T]
    (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    (h₁ : ρ 1 = 1) (hm : ∀ a b, ρ (a*b) = ρ b * ρ a)
    (hc : ∀ a, ρ a = a → ∃ c : ℂ, a = c • 1) :
    InvariantExtension j (symmetricSpace L ρ) := by
  intro d f hf
  have hs : (fun x ↦ diagonalValue f (diagonalSection L x)) ∈
      Algebra.adjoin ℂ (restrictedInvariants (diagonalSection L) : Set ((I → ℂ) → ℂ)) := by
    apply SetLike.le_def.mp (Algebra.adjoin_le ?_) (diagonalSection_symmetric L j ρ
      (fun z ↦ by rw [map_smul,h₁]) hK f hf)
    rintro _ ⟨m,rfl⟩
    exact powerSum_restriction L m
  obtain ⟨F,hF,hφ⟩ := invariant_of_adjoin (diagonalSection L) f (Set.Subset.refl _) hs
  refine ⟨F,hF,?_⟩
  exact diagonal_eq_of_regular_section j (symmetricSpace L ρ) (diagonalSection L)
    (diagonalSection_mem L ρ h₁) (symmetricSpace_stable L j ρ hK hm)
    regularHeights (regular_section L j ρ hK hc) f F hf (fun Z ↦ hF (j Z)) hφ

end ClassicalFPP.SectionNine.CompactInduction
