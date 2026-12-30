import ClassicalFPP.SectionEightAxisForm
import ClassicalFPP.SectionEightCharacterAction
import AlgebraicFPP.CharacterCoefficient
import AlgebraicFPP.AdjointEvaluation

/-! Coefficients on the exterior type after normalization by the inducing character. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule

open CategoryTheory ABPTV Langlands.HarishChandra WithConv
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "I" => Fin (r+1)
local notation "A₀" i:arg => C.splitAxis hd i
variable [R : P.pairCoordinates.Presentation]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  {M : HC.{0} R.pair} (F : CharacterCoefficient R M)
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    F.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (hu : ∀ z v, F.value (U z v) = areaDual δ z (e v))
local notation "X" v:arg => C.exteriorDirection hd ε (e v)

include hs he hu in
theorem normalized_plane_coefficient (i : I) (v : V) :
    F.normalizedCoefficient (planeMaps U i v) =
      adjointEvaluation C.axisForm (X v) P.pairCoordinates (A₀ i) := by
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  have hp := adjointEvaluation_apply C.axisForm (X v) P.pairCoordinates (R.pointsEquiv k) (A₀ i)
  change R.point k _ = C.axisForm (A₀ i) (atPoint (R.point k) P.adjoint (X v)) at hp
  rw [hp,show atPoint (R.point k) P.adjoint = R.pair.adjoint k from R.adjoint _]
  apply mul_left_cancel₀ (F.character_ne k)
  rw [F.scale_at,← (planeMaps U i).isIntertwining _ _,planeMaps,hu,
    ← C.axisForm_exterior hd ε hs i,he,map_smul,smul_eq_mul]

end ClassicalFPP.SectionEight.StarCoordinates
