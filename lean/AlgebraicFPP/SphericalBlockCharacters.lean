import AlgebraicFPP.SphericalMixedComparison
import AlgebraicFPP.SphericalOppositeTrace

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra ABPTV RationalComodule CompactMultiplicity

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

open CategoryTheory SectionFour
open scoped ComplexConjugate
variable [Nonempty T] {M M' : Subgroup R.K} {X Y : GK.{0} R.pair}
    {J₀ : HC.{0} R.pair} {χ ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}
local notation "σ₀" => Equiv.refl (Fin (n+1))
local notation "d" => (Fintype.card T : ℝ)^2

/-- Hermitian symmetry of the two central characters at opposite
parameters for an arbitrary block size. -/
theorem block_opposite_character (Γ : PairConjugation P) (K : CompactRealization A)
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (t : TraceCoordinates P (upperBlocks L))
    (hr : ∀ Z : upperBlocks L, ∃ U : upperBlocks L, Γ.lie Z.val = U.val ∧
      ∀ j, blockCharacter L U.val j = conj (blockCharacter L Z.val j))
    (ν : I → ℝ) (G : CompactInduction R M' Y) (F : CompactInduction R M X)
    (hg : ∀ (Z : upperBlocks L) v, G.value (Y.lieAction Z.val v) =
      normalizedExponent (d) (-ν) σ₀ (blockCharacter L Z.val) * G.value v)
    (hf : ∀ (Z : upperBlocks L) v, F.value (X.lieAction Z.val v) =
      normalizedExponent (d) ν σ₀ (blockCharacter L Z.val) * F.value v)
    (hY : HasInfinitesimalCharacter Y.lieAction χ)
    (hJ : HasInfinitesimalCharacter J₀.obj.lieAction ψ)
    (hsub : J₀.obj.IsSubquotient X)
    (hs : ∃ v : J₀.obj.V, v ≠ 0 ∧ ∀ k, J₀.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J₀).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) : χ = ψ := by
  refine G.opposite_character F Γ K hΓ (upperBlocks L) t
    (fun U ↦ normalizedExponent (d) (-ν) σ₀ (blockCharacter L U.val))
    ?_ ?_ hY hJ hsub hs H hH
  · intro Z v
    obtain ⟨U,hU,he⟩ := hr Z
    rw [hU,hg,normalizedExponent_conj (d) (-ν) σ₀ he]
  · intro U v
    rw [hf,← upper_opposite_trace L ν U,add_sub_cancel_left]

end ClassicalFPP.SectionNine.CompactInduction
