import AlgebraicFPP.SphericalMatrixIntegral
import ClassicalFPP.SphericalActiveGradingTransport
import ClassicalFPP.SphericalActiveCoarseStability
import ClassicalFPP.SphericalActiveSpectators
import ClassicalFPP.SphericalActiveRotations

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
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


open ActiveBlock
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- The action on matrices is induced by the adjoint action. This definition
does not require the defining representation to descend to the group. -/
def matrixAdjoint (R : P.Presentation) (L : l ≃ₗ⁅ℂ⁆ (Full)) (k : R.K) :
    (Full) ≃ₗ⁅ℂ⁆ (Full) :=
  (L.symm.trans (LieEquiv.ofBijective
    (⟨R.pair.adjoint k, R.pair.map_lie k _ _⟩ : l →ₗ⁅ℂ⁆ l)
    (Representation.apply_bijective R.pair.adjoint k))).trans L

theorem matrixAdjoint_apply (R : P.Presentation) (L : l ≃ₗ⁅ℂ⁆ (Full)) (k : R.K) (Y : Full) :
    matrixAdjoint R L k Y = L (R.pair.adjoint k (L.symm Y)) := rfl

theorem matrixAdjoint_image (R : P.Presentation) (L : l ≃ₗ⁅ℂ⁆ (Full)) (k : R.K) (Y : l) :
    matrixAdjoint R L k (L Y) = L (R.pair.adjoint k Y) := by
  rw [matrixAdjoint_apply, L.symm_apply_apply]

theorem matrixAdjoint_fixed (R : P.Presentation) (L : l ≃ₗ⁅ℂ⁆ (Full)) (k : R.K) (Y : Full) :
    matrixAdjoint R L k Y = Y ↔ R.pair.adjoint k (L.symm Y) = L.symm Y := by
  rw [matrixAdjoint_apply]
  constructor
  · intro h
    exact L.injective (h.trans (L.apply_symm_apply Y).symm)
  · intro h
    rw [h, L.apply_symm_apply]

/-- The upper triangular parabolic with the prescribed block sizes. -/
def upperBlocks (L : l ≃ₗ⁅ℂ⁆ (Full)) : LieSubalgebra ℂ l :=
  (triangular n T).comap L.toLieHom

/-- The split character is given by the traces of the diagonal blocks,
divided by their common size. -/
def blockCharacter (L : l ≃ₗ⁅ℂ⁆ (Full)) : l →ₗ[ℂ] (I → ℂ) :=
  ActiveBlock.diagonal.comp L.toLinearEquiv.toLinearMap

theorem blockCharacter_apply (L : l ≃ₗ⁅ℂ⁆ (Full)) (Y : l) :
    blockCharacter L Y = ActiveBlock.diagonal (L Y) := rfl

end CompactInduction
end SectionNine
end ClassicalFPP
