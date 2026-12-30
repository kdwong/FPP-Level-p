import ClassicalFPP.SectionEightCharacterFamily
import ClassicalFPP.SectionEightTerminalOperator
import ClassicalFPP.SectionEightAffineDirections
import ClassicalFPP.SectionEightPlaneCyclicGeneration

/-! Cyclic generation of each required exterior plane on the closed dominant chamber. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open SectionNine Signed Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "M" => stabilizerGroup P (C.splitElement hd) R
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)

variable (t : ℝ)
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ x, CharacterCoefficient R (X x))
  (hχ : ∀ x y, (F x).character = (F y).character)
  (hF : ∀ x y, (F x).InducingEvaluation (stabilizerGroup P (C.splitElement hd) R)
    (C.splitParabolic hd) (fun Z ↦ splitExponent δ x (C.axial hd Z.val) +
      C.residualTrace hd (t:ℂ) Z.val) (X y))
  {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ x k v, C.exteriorDirection hd ε (e (τ k v)) =
    (F x).character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : ∀ x, (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap (X x).obj.compactAction)
  (hu : ∀ x z v, (F x).value (U x z v) = areaDual δ z (e v))

local notation "s₀" => (fun x ↦ CharacterCoefficient.vector (F x))
local notation "U₀" => (fun x ↦ planeMaps (U x))

open DualTraceFamilies
open PlaneOperators
variable (hc : ∀ x, ∀ Y : P.k, (X x).obj.lieAction Y.val (F x).vector =
    C.determinantTrace (t:ℂ) Y.val • (F x).vector)


include hA hK K hP hr hχ hF hs he hu hc in
theorem character_plane_generation {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
    (ht : |t| ≤ 1/2) (hε : ε*t = -|t|)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    (i : I) (hi : 0 < planeCoefficients (1/2 + δ + ε*t) ξ i) (v : V) :
    planeMaps (U ξ) i v ∈ cyclicSpace (X ξ).obj.lieAction (F ξ).vector := by
  let w (j : I) := e.symm (basic (axis j 0) (axis j 1))
  have hw (j : I) : e (w j) = basic (axis j 0) (axis j 1) := e.apply_symm_apply _
  have hv (x : I → ℝ) (y : I → ℂ) (j : I) : (F x).value (U x y (w j)) = y j := by
    rw [hu,hw,areaDual_plane]
  have hψ (x : I → ℝ) (k : R.K) :
      (X x).obj.compactAction k (F x).vector = (F 0).character k • (F x).vector := by
    rw [(F x).eigen,hχ x 0]
  let Y := (C.exteriorDirection hd ε).comp e.toLinearMap
  have hY (j : I) : Y (w j) =
      if ε = 1 then C.splitPositive hd j else C.splitNegative hd j := by
    change C.exteriorDirection hd ε (e (w j)) = _
    rw [hw,C.exteriorDirection_plane]
  obtain ⟨Z,c,hZ,hc₀⟩ := C.affine_directions hd T hδ (t:ℂ) C.planeFamilies.b
  have h₀ : (0:ℝ) ≤ 1/2 + δ + ε*t := by linarith [Nat.cast_nonneg (α := ℝ) δ]
  refine C.cyclic_generation hd R hK X (s₀) U (fun x ↦ (F x).value) w hv
    (F 0).character hψ Y (he 0) ε hY (fun j ↦ (Z j).val) c
    (fun j ↦ C.determinantTrace (t:ℂ) (Z j).val) (fun x ↦ (F x).normalized)
    (fun x j ↦ hc x (Z j)) ?_ h₀ (C.family_action hd t X F hF ε hs e he U hu hc T hδ)
    (C.exchange_operator hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc)
    (C.terminal_operator hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc T hδ ht) hξ hn i hi v
  intro x j u
  rw [← hc₀ x j,C.inducing_apply]
  exact (hF x x).differential ⟨_,hZ j⟩ u

end ClassicalFPP.SectionEight.StarCoordinates
