import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureRowDifferential

/-! The two compact defining actions for the oriented rows. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

theorem top_defining_row (hp : HasSignatureAction P) (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1) :
    ∃ c : RationalRepresentation A₀ (RowSpace ε a),
      DefiningRow (D := D) (fun j ↦ (e₀) (.inl j)) c := by
  let u : CompactRowIndex (Fin ε) (Fin a) → Idx := Sum.inl ∘ s.top.axis
  have hu : Function.Injective u := fun _ _ h ↦ s.top.involutive.injective (Sum.inl.inj h)
  have hr : ∀ i j, (color) i = (color) (u j) → i ∈ Set.range u := by
    rintro (i | i) j h
    · exact ⟨s.top.axis i,congrArg Sum.inl (s.top.involutive i)⟩
    cases h
  obtain ⟨c,hd⟩ := signature_row_differential P hθ D hD hp hs hc u hu hr
  refine ⟨c,fun Y x i ↦ ?_⟩
  rw [hd]
  change compactRowCartanWeight (fun j ↦ (basis₀) (.inl j) Y) (s.top.axis i) * x i = _
  rw [s.top.weight]
  have he : (fun j ↦ s.top.unit j • (basis₀) (.inl j) Y) =
      (fun j ↦ (e₀) (.inl j) Y) := by
    funext j
    exact (s.apply (basis₀) (.inl j) Y).symm
  rw [he]

theorem bottom_defining_row (hp : HasSignatureAction P) (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1) :
    ∃ c : RationalRepresentation A₀ (RowSpace δ b),
      DefiningRow (D := D) (fun j ↦ (e₀) (.inr j)) c := by
  let u : CompactRowIndex (Fin δ) (Fin b) → Idx := Sum.inr ∘ s.bottom.axis
  have hu : Function.Injective u := fun _ _ h ↦ s.bottom.involutive.injective (Sum.inr.inj h)
  have hr : ∀ i j, (color) i = (color) (u j) → i ∈ Set.range u := by
    rintro (i | i) j h
    · cases h
    exact ⟨s.bottom.axis i,congrArg Sum.inr (s.bottom.involutive i)⟩
  obtain ⟨c,hd⟩ := signature_row_differential P hθ D hD hp hs hc u hu hr
  refine ⟨c,fun Y x i ↦ ?_⟩
  rw [hd]
  change compactRowCartanWeight (fun j ↦ (basis₀) (.inr j) Y) (s.bottom.axis i) * x i = _
  rw [s.bottom.weight]
  have he : (fun j ↦ s.bottom.unit j • (basis₀) (.inr j) Y) =
      (fun j ↦ (e₀) (.inr j) Y) := by
    funext j
    exact (s.apply (basis₀) (.inr j) Y).symm
  rw [he]

end ClassicalFPP.SectionSix
