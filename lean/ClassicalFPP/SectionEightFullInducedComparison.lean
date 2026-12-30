import ClassicalFPP.SectionEightSplitInducedComparison
import ClassicalFPP.SectionEightExteriorNeighborWeight
import ClassicalFPP.SectionEightIntervalSpectrum
import ClassicalFPP.SectionEightInvariantExtension

/-! The compact character determines the inducing line and both possible exterior-square comparisons. -/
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
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups Areas
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
variable {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d : ℤ} {μ : CompactType A}
local notation "S" => Sites.ofWeight m hm hp
local notation "twist₀" => (d:ℝ)/2
local notation "A₁" => ℂ ⊗[ℝ] A

include T hδ hA hK K hP hr in
theorem full_induced_comparison (W : Longest (S) n d) (hw : D.IsHighestWeight μ (C.weight m))
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ i, 0 ≤ ξ i)
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (𝔤)) →ₐ[ℂ] ℂ}
    (hχ : ∀ (Y : HC.{0} R.pair) (G : CharacterCoefficient R Y),
      G.InducingEvaluation (stabilizerGroup P H R) (q)
        (fun Z ↦ splitExponent δ ξ (C.axial hd Z.val) +
          C.residualTrace hd ((d:ℂ)/2) Z.val) Y → HasInfinitesimalCharacter Y.obj.lieAction χ)
    {J : HC.{0} R.pair} (hJ : Simple J) (hχJ : HasInfinitesimalCharacter J.obj.lieAction χ)
    (hj : J.obj.toJointRepresentation.ContainsType (R.action μ.action))
    (hHJ : ∃ B₀, HermitianOn R J B₀)
    (j : ℤ) (hperm : Permitted (S) n d j) (τ : CompactType A)
    (hτ : D.IsHighestWeight τ (C.weight (newRow (S) m n d j))) (hN : D.IsNeighbor μ τ) :
    Nonempty (PlaneComparison R (P.pairCoordinatesConjugation hP)
      J μ τ ξ δ (twist₀) (j:ℝ)) := by
  obtain ⟨b,η,hb,hη⟩ := W.toRetains.determinant_character C hA hK hw
  have hs : (j:ℝ) = 1 ∨ (j:ℝ) = -1 := by rcases hperm.sign with rfl|rfl <;> simp
  obtain ⟨e,he⟩ := C.full_exterior_equiv hd hA hK b η hb W.toRetains hη
    (by omega) hperm hτ hN
  have ht : ((twist₀ : ℝ) : ℂ) = (d:ℂ)/2 := by push_cast <;> rfl
  have hc := cartan_character_reduction P η (C.invariant_extension hd T hδ) K.linearlyReductive
  refine C.split_induced_comparison hd T hδ hA hK K hP hr (twist₀) η ?_
    (W.toRetains.character_dimension C hA hK hw) b hb (j:ℝ) hs e he W.twist_bound
    hperm.end_value hξ hn hc ?_ hJ hχJ hj hHJ
  · rw [ht]
    exact hη
  · rw [ht]
    exact hχ

end ClassicalFPP.SectionEight.StarCoordinates
