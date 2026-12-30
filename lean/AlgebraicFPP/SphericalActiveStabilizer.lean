import AlgebraicFPP.SimultaneousStabilizer
import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.SphericalActiveMergedAxes
import ClassicalFPP.SphericalActiveRotationMatrix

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

variable [FiniteDimensional ℂ l]
open CompactHecke

/-- The projections distinguishing the two active rows, taken together,
from each of the other rows. -/
def activeProjections (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) (j : I) : l :=
  L.symm (mergedAxes T i j)

/-- The coordinate algebra of the compact subgroup acting on the two
active rows and preserving all other rows separately. -/
abbrev activeCoordinate (P : GKCoordinates (ℂ ⊗[ℝ] A) l) (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) :=
  familyStabilizer P.adjoint (activeProjections L i)

def activeRestriction (P : GKCoordinates (ℂ ⊗[ℝ] A) l) (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) :
    (ℂ ⊗[ℝ] A) →ₐc[ℂ] activeCoordinate P L i :=
  familyRestriction P.adjoint (activeProjections L i)

theorem activeRestriction_surjective (P : GKCoordinates (ℂ ⊗[ℝ] A) l)
    (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) :
    Function.Surjective (activeRestriction P L i) :=
  familyRestriction_surjective _ _

theorem active_points (R : P.Presentation) (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) (k : R.K) :
    (∃ t : Points (activeCoordinate P L i),
      inducedCompactMap (activeRestriction P L i) R t = k) ↔
      ∀ j, matrixAdjoint R L k (mergedAxes T i j) = mergedAxes T i j := by
  unfold activeRestriction
  rw [simultaneous_points]
  exact forall_congr' fun j ↦ (matrixAdjoint_fixed R L k (mergedAxes T i j)).symm

theorem activeProjections_real (Γ : PairConjugation P)
    (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n)
    (h : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j)) :
    ∀ j, Γ.lie (activeProjections L i j) = activeProjections L i j := by
  intro j
  unfold activeProjections mergedAxes
  split
  · rw [pairAxis, map_add, map_add, h, h]
  split
  · rw [map_zero, map_zero]
  exact h j

include R in
/-- The compact tangent rotations lift without any choice of a global
matrix action of the covering group. -/
theorem active_tangent (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (hD : Supported i (L (P.inclusion D))) :
    ∃ E, coordinateTangentMap (activeRestriction P L i) E = D := by
  apply simultaneous_tangent R
  intro j
  have h := hD.mergedAxes_commute j
  have hz : L ⁅P.inclusion D,activeProjections L i j⁆ = L 0 := by
    rw [L.map_lie,activeProjections,L.apply_symm_apply,h,map_zero]
  exact L.injective hz

include R in
theorem active_rotation (L : l ≃ₗ⁅ℂ⁆ (Full)) (i : Fin n) (E G : Mat)
    (h : ∃ D, L (P.inclusion D) = rotation i E G) :
    ∃ D, L (P.inclusion (coordinateTangentMap (activeRestriction P L i) D)) =
      rotation i E G := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨U, hU⟩ := active_tangent (R := R) L i D
    (by rw [hD]; exact rotation_supported i E G)
  exact ⟨U, by rw [hU,hD]⟩

end CompactInduction
end SectionNine
end ClassicalFPP
