import AlgebraicFPP.AdjointCovariant
import AlgebraicFPP.SphericalMatrixSplitting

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
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I


namespace CompactInduction
open ActiveBlock CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))
    (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X) (hi : Function.Involutive ρ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))

variable (X : GK.{0} R.pair)

/-- The group covariance of the Lie action in full matrix coordinates. -/
theorem matrix_group_covariance (k : R.K) (Z : Full) (v : X.V) :
    X.compactAction k (X.lieAction (L.symm Z) v) =
      X.lieAction (L.symm (matrixAdjoint R L k Z)) (X.compactAction k v) := by
  rw [matrixAdjoint_apply,L.symm_apply_apply]
  exact X.isGK.2.1 k _ _

include hK in
/-- Differentiating a matrix covariant gives the commutator with every
skew matrix, including the compact diagonal blocks. -/
theorem matrix_infinitesimal_covariance (F : (Full) →ₗ[ℂ] X.V)
    (hF : ∀ k Z, X.compactAction k (F Z) = F (matrixAdjoint R L k Z))
    (W : Full) (hW : Skew ρ W) (Z : Full) :
    X.lieAction (L.symm W) (F Z) = F ⁅W,Z⁆ := by
  let G := F.comp L.toLinearEquiv.toLinearMap
  have hg : ∀ k Y, X.compactAction k (G Y) = G (R.pair.adjoint k Y) := by
    intro k Y
    change X.compactAction k (F (L Y)) = F (L _)
    rw [hF,matrixAdjoint_image]
  have hw : L.symm W ∈ P.inclusion.range := by
    rwa [hK,L.apply_symm_apply]
  have hd := adjoint_covariant_differential R X G hg (L.symm W) hw (L.symm Z)
  change X.lieAction (L.symm W) (F (L (L.symm Z))) =
    F (L ⁅L.symm W,L.symm Z⁆) at hd
  rwa [L.map_lie,L.apply_symm_apply,L.apply_symm_apply] at hd

/-- Evaluation of a Lie derivative splits into a parabolic eigenvalue and
a compact derivative. The diagonal part of the compact summand vanishes. -/
theorem matrix_evaluation_split (φ : Module.Dual ℂ X.V)
    (he : ∀ (U : upperBlocks L) v, φ (X.lieAction U.val v) =
      normalizedExponent d ν (Equiv.refl _) (blockCharacter L U.val) * φ v)
    (Z : Full) (v : X.V) :
    φ (X.lieAction (L.symm Z) v) =
      normalizedExponent d ν (Equiv.refl _) (ActiveBlock.diagonal Z) * φ v +
        φ (X.lieAction (L.symm (skewPart ρ Z)) v) := by
  let U := L.symm (Z - skewPart ρ Z)
  have hu : L U = Z - skewPart ρ Z := L.apply_symm_apply _
  have hU : U ∈ upperBlocks L := by
    change L U ∈ triangular n T
    rw [hu]
    exact skewPart_upper ρ Z
  have h := he ⟨U,hU⟩ v
  change φ (X.lieAction U v) =
    normalizedExponent d ν (Equiv.refl _) (blockCharacter L U) * φ v at h
  rw [blockCharacter_apply,hu,skewPart_diagonal] at h
  unfold U at h
  rw [map_sub,map_sub,LinearMap.sub_apply,map_sub] at h
  exact sub_eq_iff_eq_add.mp h

end CompactInduction
end SectionNine
end ClassicalFPP
