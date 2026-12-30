import AlgebraicFPP.CoveringCompactHighest

/-! The compact highest weight before determinant translation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace SectionSeven.PairCover
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "K" => AlgebraicGroupLieAlgebra ℂ (B₀)
local notation "ρ" => coordinateTangentMap (A := A₀) (B := B₀) (SectionSeven.PairCover.coordinates L)

theorem restrictedType_tangent (τ : CompactType A) (D : K) (v : Fin τ.dim → ℂ) :
    LinearMap.tensorComponent (tangentFunctional (B₀) D)
      ((corestrictCompactType L.coordinates.toCoalgHom L.injective τ).action.coact v) =
    LinearMap.tensorComponent (tangentFunctional (A₀) ((ρ) D)) (τ.action.coact v) := by
  rw [coordinateTangentMap_functional]
  exact corestrict_coactComponent L.coordinates.toCoalgHom τ.action (tangentFunctional (B₀) D) v

theorem restrictedType_highest {p q : ℕ}
    (f : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (τ : CompactType A) (w : UnitaryWeight p q)
    (hw : UnitaryCompactHighest (p := p) (q := q)
      (fun D ↦ f (P.inclusion D)) 0 τ w) :
    UnitaryCompactHighest (p := p) (q := q) (fun D ↦ f (L.lie (Q.inclusion D))) 0
      (corestrictCompactType L.coordinates.toCoalgHom L.injective τ) w := by
  obtain ⟨v,hv,hdiag,hupper⟩ := hw
  refine ⟨v,hv,?_,?_⟩
  · intro D h₁ h₂
    have h := hdiag ((ρ) D)
    simp only [← L.inclusion D] at h
    rw [L.restrictedType_tangent]
    exact h h₁ h₂
  intro D h₁ h₂
  have h := hupper ((ρ) D)
  simp only [← L.inclusion D] at h
  rw [L.restrictedType_tangent]
  exact h h₁ h₂

end SectionSeven.PairCover

end ClassicalFPP
