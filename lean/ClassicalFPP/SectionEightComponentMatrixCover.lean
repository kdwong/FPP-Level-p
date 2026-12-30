import ClassicalFPP.SectionEightComponentMatrixActions

/-! The compact covering of the ordinary unitary group on a positive component. The second block acts by the contragredient defining representation. -/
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
open SectionSeven
variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]

include hD in
theorem component_cover (K : CompactRealization A)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)
    (M : GKCoordinates (B₁) (L₀)) [R' : M.Presentation]
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (r₁) t))
    (γ : PairConjugation M) (hγ : ∀ x, (γ.lie x).val = σ x.val)
    {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T) :
    ∃ L : PairCover T.conjugation γ, ∀ z, E.lie (L.lie z) = (f₁) z := by
  have htop := C.component_matrix_action V S hg a p M hi (t₀) (t₀).injective a (S.top_level a)
  have hb : Function.Injective (b₀) := by
    intro i j h
    exact Fin.rev_injective ((contentLevelIndex S.unitaryGrade (-a)).injective h)
  have hbot := C.component_matrix_action V S hg a p M hi (b₀) hb (-a) (S.bottom_level a)
  refine unitary_matrix_cover E (generated_connected (U₁)) γ (f₁)
    (fun z ↦ C.component_real_form V S hg a ha hr z _ (hγ z))
    (C.component_all_blocks hD V S hg a ha K hk M hi) _ _ ?_ htop
    (RationalMatrixDifferential.contragredient R'.separates hbot)
  intro t
  apply C.component_blocks V S hg a ha
  rw [hi,← (show P.inclusion.range = P.k from P.range_eq_fixed)]
  exact ⟨_,rfl⟩

end StarCoordinates

end ClassicalFPP.SectionEight
