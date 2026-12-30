import AlgebraicFPP.CoveringCharacter
import AlgebraicFPP.UnitaryCompactDifferential
import ClassicalFPP.CorestrictionTensor

/-! The determinant translation on both compact rows of the covering group. -/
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
attribute [local instance 100] LieRing.ofAssociativeRing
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
local notation "K" => AlgebraicGroupLieAlgebra ℂ (B₀)
local notation "ρ" => coordinateTangentMap (A := A₀) (B := B₀) (SectionSeven.PairCover.coordinates L)
variable {p q : ℕ}
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

theorem shiftedType_tangent (τ : CompactType A) (D : K) (v : Fin τ.dim → ℂ) :
    LinearMap.tensorComponent (tangentFunctional (B₀) D) ((L.shiftedType χ τ).action.coact v) =
    LinearMap.tensorComponent (tangentFunctional (A₀) ((ρ) D)) (τ.action.coact v) +
      χ.differential (Q.inclusion D) • v := by
  letI := corestrictRationalComodule L.coordinates.toCoalgHom τ.action
  refine (differential_twist χ.value D v).trans ?_
  rw [χ.tangent,coordinateTangentMap_functional]
  exact congrArg (fun y ↦ y + tangentFunctional (B₀) D (χ.value : B₀) • v)
    (corestrict_coactComponent L.coordinates.toCoalgHom τ.action (tangentFunctional (B₀) D) v)

/-- Decomposition of the trace along the two compact rows. -/
theorem row_trace (X : UnitaryMatrixLie p q) :
    X.trace = (∑ i, X ((a₁) i) ((a₁) i)) + ∑ j, X ((a₂) j) ((a₂) j) := by
  rw [Matrix.trace,← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)),
    Fintype.sum_sum_type]
  rfl

theorem shiftedType_highest
    (f : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (u : ℝ)
    (ht : ∀ y, χ.differential y = -(u : ℂ) * (f (L.lie y)).trace)
    (τ : CompactType A) (w : UnitaryWeight p q)
    (hw : UnitaryCompactHighest (p := p) (q := q)
      (fun D ↦ f (P.inclusion D)) 0 τ w) :
    UnitaryCompactHighest (p := p) (q := q) (fun D ↦ f (L.lie (Q.inclusion D))) u
      (L.shiftedType χ τ) w := by
  obtain ⟨v,hv,hdiag,hupper⟩ := hw
  refine ⟨v,hv,?_,?_⟩
  · intro D h₁ h₂
    have h := hdiag ((ρ) D)
    simp only [← L.inclusion D] at h
    rw [L.shiftedType_tangent,h h₁ h₂,ht,row_trace,← add_smul]
    congr 1
    simp only [Complex.ofReal_zero,sub_zero,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  intro D h₁ h₂
  have h := hupper ((ρ) D)
  simp only [← L.inclusion D] at h
  rw [L.shiftedType_tangent,h h₁ h₂,ht,row_trace]
  simp only [show ∀ i, f (L.lie (Q.inclusion D)) ((a₁) i) ((a₁) i) = 0 from
      fun i ↦ h₁ i i (lt_irrefl _),
    show ∀ j, f (L.lie (Q.inclusion D)) ((a₂) j) ((a₂) j) = 0 from
      fun j ↦ h₂ j j (lt_irrefl _),
    Finset.sum_const_zero,add_zero,mul_zero,zero_smul]

end SectionSeven.PairCover

end ClassicalFPP
