import ClassicalFPP.SectionEightCharacterAxis
import ClassicalFPP.SectionEightCharacterAction
import ClassicalFPP.SectionEightExteriorDirections
import ClassicalFPP.SectionEightAreaCoordinates

/-! The Lie action on the entire twisted exterior square is determined by its evaluations on coordinate wedges. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℝ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV Areas
variable [R : P.pairCoordinates.Presentation] {M : HC.{0} R.pair}
  (F : CharacterCoefficient R M)
  (hF : ∀ Y : C.splitParabolic hd, ∀ w, F.value (M.obj.lieAction Y.val w) =
    C.inducingDifferential hd T hδ (t:ℂ) x Y * F.value w)
  (hc : ∀ Y : P.k, M.obj.lieAction Y.val F.vector =
    C.determinantTrace (t:ℂ) Y.val • F.vector)
local notation "α" => C.inducingDifferential hd T hδ (t:ℂ) x
local notation "ρ" => M.obj.lieAction
variable {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    F.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (hu : ∀ y v, F.value (U y v) = areaDual δ y (e v))

include hF hc hs he hu in
theorem character_exterior (v : V) :
    (ρ) (C.exteriorDirection hd ε (e v)) F.vector =
      areaMap (planeMaps U) (planeCoefficients (1/2 + δ + ε*t) x) v := by
  let w (i : I) := e.symm (basic (axis i 0) (axis i 1))
  have hw (i : I) : e (w i) = basic (axis i 0) (axis i 1) := e.apply_symm_apply _
  have hv (y : I → ℂ) (i : I) : F.value (U y (w i)) = y i := by
    rw [hu,hw,areaDual_plane]
  let X := (C.exteriorDirection hd ε).comp e.toLinearMap
  refine action_eq_areaMap (M := M) U F.value w hv F.vector F.character F.eigen
    X he (planeCoefficients (1/2 + δ + ε*t) x) ?_ v
  intro i
  change F.value ((ρ) (C.exteriorDirection hd ε (e (w i))) F.vector) = _
  rw [hw,C.exteriorDirection_plane]
  exact C.character_axis hd T hδ t x F hF hc ε hs i

end ClassicalFPP.SectionEight.StarCoordinates
