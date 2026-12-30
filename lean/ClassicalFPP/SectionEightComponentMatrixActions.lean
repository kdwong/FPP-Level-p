import ClassicalFPP.SectionEightComponentCompactRange
import ClassicalFPP.SectionEightDefiningProjection
import AlgebraicFPP.RationalMatrixSubspace
import AlgebraicFPP.GeneratedConnected

/-! The defining projection on each signed coordinate subspace gives a rational differential on the connected compact factor. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a
local notation "y₁" => (fun i : Fin p₀ ↦ (finSumFinEquiv (Sum.inl i : Fin p₀ ⊕ Fin q₀)))
local notation "y₂" => (fun j : Fin q₀ ↦ (finSumFinEquiv (Sum.inr j : Fin p₀ ⊕ Fin q₀)))
local notation "θ" => complexificationLieEquiv (CartanPair.theta P)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "B₁" => ℂ ⊗[ℝ] A₁
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (B₁)
local notation "r₁" => CompactFactor.restrict (U₁)
open ABPTV RationalComodule
namespace StarCoordinates

include hg in
theorem component_matrix_action (p : DefiningProjection P C.phi)
    (M : GKCoordinates (B₁) (L₀)) [R' : M.Presentation]
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (r₁) t))
    {d : ℕ} (e : Fin d → Fin n) (he : Function.Injective e) (b : ℝ)
    (hb : ∀ i, i ∈ Set.range e ↔ S.unitaryGrade i = b) :
    RationalMatrixDifferential (B := B₁) (fun t ↦ fun i j ↦
      (C.phi (M.inclusion t).val).val (.inl (e i)) (.inl (e j))) := by
  haveI : FiniteDimensional ℂ (𝔨₁) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap R'.injective
  let X : 𝔨₁ → Matrix (Fin n) (Fin n) ℂ := fun t i j ↦
    (C.phi (M.inclusion t).val).val (.inl i) (.inl j)
  refine rational_submatrix R'.separates (generated_connected (U₁)) (r₁) p.action e he X ?_ ?_
  · intro t i j
    exact (p.differential _ i j).trans (by unfold X; rw [hi])
  intro t i j h
  have hc := (centralizer_coordinates C.phi Q.grading.val (D₀)
    (C.unitary_diagonal V S hg) (M.inclusion t).val).mp (M.inclusion t).property.2
  have hh := (commute_diagonal_iff _ _).mp hc (.inl i) (.inl (e j)) h
  have h' : S.unitaryGrade i = S.unitaryGrade (e j) := Complex.ofReal_injective hh
  exact (hb i).mpr (h'.trans ((hb _).mp ⟨j,rfl⟩))

end StarCoordinates

end ClassicalFPP.SectionEight
