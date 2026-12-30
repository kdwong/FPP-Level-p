import AlgebraicFPP.SphericalTranslation
import AlgebraicFPP.SphericalRestriction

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


namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair}
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule

variable (φ : Module.Dual ℂ X.V)
  (hφ : ∀ m ∈ M, ∀ v, φ (X.compactAction m v) = φ v)

private theorem scalar_coefficient (k : R.K) (v : X.V) :
    letI := (Representations.coaction (P := P) (R := R) X)
    R.point k (matrixCoefficient (C := ℂ ⊗[ℝ] A) φ v) =
      φ (X.compactAction k v) := by
  letI := (Representations.coaction (P := P) (R := R) X)
  have h := matrixCoefficient_atPoint (Representations.coaction (P := P) (R := R) X)
    (R.pointsEquiv k) φ v
  rw [show (R.pointsEquiv k).ofConv = R.point k from rfl,← R.action_apply,
    Representations.action_coaction] at h
  exact h

/-- The compact coefficient of an invariant inducing functional. -/
def restrictionMap (h : ∀ m ∈ M, ∀ v, φ (X.compactAction m v) = φ v) :
    X.V →ₗ[ℂ] functions R M := by
  letI := (Representations.coaction (P := P) (R := R) X)
  refine (matrixCoefficientHom (B := ℂ ⊗[ℝ] A) φ).toLinearMap.codRestrict
    (functions R M).toSubmodule ?_
  intro v
  change matrixCoefficient (C := ℂ ⊗[ℝ] A) φ v ∈ leftInvariantFunctions R M
  intro m hm k
  rw [scalar_coefficient,scalar_coefficient,map_mul]
  exact h m hm _

theorem restrictionMap_at (k : R.K) (v : X.V) :
    R.point k (restrictionMap φ hφ v).val = φ (X.compactAction k v) :=
  scalar_coefficient φ k v

theorem restrictionMap_identity (v : X.V) :
    atIdentity R M (restrictionMap φ hφ v) = φ v := by
  change R.point 1 (restrictionMap φ hφ v).val = _
  rw [restrictionMap_at,map_one]
  rfl

theorem restrictionMap_action (k : R.K) (v : X.V) :
    restrictionMap φ hφ (X.compactAction k v) =
      R.action (functions R M).instComodule k (restrictionMap φ hφ v) := by
  apply functions_ext
  intro g
  rw [translation,restrictionMap_at,restrictionMap_at,map_mul]
  rfl

end CompactInduction
end SectionNine
end ClassicalFPP
