import ClassicalFPP.SectionEightOrdinaryPlaneTrace
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.SectionEightPlaneActions

/-! Evaluation on the two noncompact root spaces of a split plane. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionFour

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ P.preservesBracket) Z
local notation "b" => N.parameterEvaluation P.preservesBracket χ Z

include T in
/-- The two signs of the determinant twist in the exterior directions
of the normalized principal series. Here the compact coroot has two
unit entries, and $t$ is the determinant exponent. -/
theorem split_evaluation
    (hd : n = 2*r + δ) (hδ : δ ≤ 1)
    (hp : N.parabolicData.parabolic = C.splitParabolic hd)
    (hn : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace (C.splitElement hd))
    (j : Fin r) (u t : ℝ) (s : (S).V)
    (hz : ∀ ha, Z.action (N.parabolicData.projection ⟨C.splitAxis hd j,ha⟩) = 0)
    (hχ : ∀ ha, χ.differential ⟨C.splitAxis hd j,ha⟩ = 2*(u:ℂ))
    (hs : (S).action ((C.splitCoroot hd j : P.k) : 𝔤) s = (2*(t:ℂ)) • s) :
    let z := (u:ℂ) + (2 * ((r:ℂ) - 1 - j.val) + 1/2 + δ)
    (b) ((S).action (C.splitPositive hd j) s) = (z+t) • (b) s ∧
    (b) ((S).action (C.splitNegative hd j) s) = (z-t) • (b) s := by
  obtain ⟨U,_,hu,hU,_⟩ := T.exists_plane_cayley hd hδ
  have hrange : LinearMap.range (U.toLinearEquiv.toLinearMap.comp N.parabolicData.radicalEmbedding) =
      (positiveRootSubalgebra T.cartan.h (T.element (splitHeight r))).toSubmodule := by
    rw [LinearMap.range_comp,hn,map_positiveAdjointSpace,hU,positiveAdjointSpace_eq]
  have ha : C.splitAxis hd j ∈ N.parabolicData.parabolic := by
    rw [hp]
    exact C.splitAxis_mem hd j
  have hq : C.raisingPlane hd j ∈ N.parabolicData.parabolic := by
    rw [hp]
    exact C.raisingPlane_mem hd j
  exact T.normalized_plane_evaluation N χ Z hd hδ j U hrange u t s (hu j) ha hq
    (hz ha) (hχ ha) hs

include T in
/-- At the identity of the group, evaluation in a normalized basis of
the inducing line gives the individual entries of the coefficient vector. -/
theorem coefficient_at_axis {k : ℕ}
    (hd : n = 2*(k+1) + δ) (hδ : δ ≤ 1)
    (hp : N.parabolicData.parabolic = C.splitParabolic hd)
    (hn : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace (C.splitElement hd))
    (ξ : Fin (k+1) → ℝ) (t ε : ℝ) (hε : ε = 1 ∨ ε = -1) (s : (S).V)
    (b₀ : Z.V →ₗ[ℂ] ℂ) (hb : b₀ ((b) s) = 1)
    (j : Fin (k+1))
    (hz : ∀ ha, Z.action (N.parabolicData.projection ⟨C.splitAxis hd j,ha⟩) = 0)
    (hχ : ∀ ha, χ.differential ⟨C.splitAxis hd j,ha⟩ = 2*(ξ j:ℂ))
    (hs : (S).action ((C.splitCoroot hd j : P.k) : 𝔤) s = (2*(t:ℂ)) • s) :
    b₀ ((b) ((S).action (if ε = 1 then C.splitPositive hd j else C.splitNegative hd j) s)) =
      (planeCoefficients (1/2 + δ + ε*t) ξ j : ℂ) := by
  obtain ⟨he,hf⟩ := T.split_evaluation N χ Z hd hδ hp hn j (ξ j) t s hz hχ hs
  rcases hε with rfl | rfl
  · rw [if_pos rfl,he,map_smul,hb,smul_eq_mul,planeCoefficients]
    push_cast
    ring
  rw [if_neg (by norm_num : (-1:ℝ) ≠ 1),hf,map_smul,hb,smul_eq_mul,planeCoefficients]
  push_cast
  ring

end ClassicalFPP.SectionEight.DiagonalChamber
