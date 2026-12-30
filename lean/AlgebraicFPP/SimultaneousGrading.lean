import AlgebraicFPP.SimultaneousStabilizerPresentation
import ClassicalFPP.SphericalActiveSpectrum
import AlgebraicFPP.SphericalMatrixSplitting
import AlgebraicFPP.ReductiveNormalization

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
open ActiveBlock LieAlgebra ABPTV RationalComodule ReductiveGrading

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
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "axes" => fun i : Fin (n+1) ↦ L.symm (axis T i)
local notation "D" => familyStabilizer P.adjoint (axes)
local notation "r₀" => familyRestriction P.adjoint (axes)
local notation "O" => compactPullback P (r₀)
local notation "H" => standardSplit L
local notation "q" => nonnegativeAdjointSubalgebra (H)

theorem standardSplit_sum : standardSplit L = ∑ i : I, (height i : ℂ) • L.symm (axis T i) := by
  unfold standardSplit
  rw [gradingMatrix_eq,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul L.symm _ _

theorem axes_fix_split : (O).adjoint.coact (H) = (H) ⊗ₜ[ℂ] (1 : D) := by
  rw [standardSplit_sum]
  exact simultaneous_fixes_sum (P := P) (axes) (fun i ↦ (height i : ℂ))

/-- A skew upper triangular matrix is block diagonal. -/
theorem skew_upper_centralizes (ρ : Small → Small) (h₀ : ρ 0 = 0)
    (X : l) (hX : X ∈ (q)) (hs : Skew ρ (L X)) :
    X ∈ OrdinaryInduction.SRV.elementCentralizer (H) := by
  rw [split_parabolic] at hX
  rw [split_centralizer]
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  change i ≠ j at h
  rcases h.lt_or_gt with hij | hji
  · have h₁ : entry (L X) j i = 0 := by
      ext v w
      exact hX (j,v) (i,w) (not_le.mpr hij)
    have h₂ := hs j i
    rw [h₁,h₀,eq_comm,neg_eq_zero] at h₂
    exact congrArg (fun m : Small ↦ m t u) h₂
  · exact hX (i,t) (j,u) (not_le.mpr hji)

include R in
/-- Every compact tangent vector in the upper parabolic comes from the
pointwise stabilizer of the diagonal axes. -/
theorem axes_tangent_lift (ρ : Small → Small) (h₀ : ρ 0 = 0)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (X : q) (hX : X.val ∈ P.inclusion.range) :
    ∃ E, (O).inclusion E = X.val := by
  have he := skew_upper_centralizes L ρ h₀ X.val X.property ((hK _).mp hX)
  rw [split_centralizer_axes] at he
  obtain ⟨δ,hD⟩ := hX
  change P.inclusion δ = X.val at hD
  have hd (i : I) : ⁅P.inclusion δ,L.symm (axis T i)⁆ = 0 := by
    rw [hD,← lie_skew,he,neg_zero]
  obtain ⟨E,hE⟩ := simultaneous_tangent R (axes) δ hd
  exact ⟨E,(congrArg P.inclusion hE).trans hD⟩

end ClassicalFPP.SectionNine.CompactInduction
