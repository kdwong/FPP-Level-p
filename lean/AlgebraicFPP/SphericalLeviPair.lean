import AlgebraicFPP.SimultaneousGrading
import ClassicalFPP.SphericalActiveCentralizer
import ClassicalFPP.SphericalActiveParabolicTrace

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

variable (S : (compactPullback P (familyRestriction P.adjoint (fun i : Fin (n+1) ↦ L.symm (axis T i)))).Presentation)
local notation "hH" => axes_fix_split (P := P) L
local notation "G" => ReductiveGrading.leviPair (O) S (H) (hH)
local notation "Q" => ReductiveGrading.parabolicPair (O) S (H) (hH)
local notation "r" => compactPullbackMap P (r₀)

/-- The Levi pair for the ordered block parabolic has the common
stabilizer of the projections as its compact group. -/
@[instance_reducible] def axesLeviPresentation : (G).Presentation :=
  ReductiveGrading.leviPresentation (O) S (H) (hH)

theorem axes_parabolic_inclusion (v : AlgebraicGroupLieAlgebra ℂ (D)) :
    ((Q).inclusion v).val = P.inclusion (coordinateTangentMap (r₀) v) := rfl

include R in
theorem axes_parabolic_intersection (ρ : Small → Small) (h₀ : ρ 0 = 0)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (X : q) (hX : X.val ∈ P.inclusion.range) :
    X ∈ (Q).inclusion.range := by
  obtain ⟨E,hE⟩ := axes_tangent_lift L ρ h₀ hK X hX
  exact ⟨E,Subtype.ext hE⟩

variable [Nonempty T]

theorem axes_compact_trace (ρ : Small → Small)
    (ht : ∀ Z, (ρ Z).trace = Z.trace)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
    (v : AlgebraicGroupLieAlgebra ℂ (D)) :
    LinearMap.trace ℂ (q) (ad ℂ (q) ((Q).inclusion v)) = 0 := by
  apply split_compact_trace L ρ ht
  exact (hK _).mp ⟨coordinateTangentMap (r₀) v,rfl⟩

theorem split_compact_span (ρ : Small → Small) (h₀ : ρ 0 = 0)
    (hn : ∀ X, ρ (-X) = -ρ X) (hi : Function.Involutive ρ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z)) :
    (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
  rw [split_parabolic]
  exact matrix_compact_span L ρ h₀ hn hi hK

end ClassicalFPP.SectionNine.CompactInduction
