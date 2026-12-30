import ClassicalFPP.SectionEightComponentRealForm
import AlgebraicFPP.OrthogonalCutTangents

/-! The image of the compact algebra of one connected factor consists of all block diagonal matrices. -/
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

theorem component_blocks (x : L₀) (hx : x.val ∈ P.k) :
    (f₁) x = unitaryBlockDiagonal
      (fun i j ↦ (C.phi x.val).val (.inl ((t₀) i)) (.inl ((t₀) j)))
      (fun i j ↦ -(C.phi x.val).val (.inl ((b₀) j)) (.inl ((b₀) i))) := by
  have ht := C.component_theta V S hg a ha x x
    ((cartan_compact_iff_complexTheta_fixed P x.val).mp hx).symm
  have hz := (matrixTheta_eq_self_iff _ _).mp ht.symm
  ext i j
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective i
    <;> obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin p₀ ⊕ Fin q₀ ≃ Fin m₁).surjective j
  · rw [unitaryLie_top]; simp [unitaryBlockDiagonal]
  · rw [hz _ _ (by simp only [S.componentAxis_top,S.componentAxis_bottom]; simp [side])]
    simp [unitaryBlockDiagonal]
  · rw [hz _ _ (by simp only [S.componentAxis_top,S.componentAxis_bottom]; simp [side])]
    simp [unitaryBlockDiagonal]
  rw [unitaryLie_bottom]; simp [unitaryBlockDiagonal]

variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]

include hD in
theorem component_all_blocks (K : CompactRealization A)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (M : GKCoordinates (B₁) (L₀))
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (r₁) t))
    (X : Matrix (Fin p₀) (Fin p₀) ℂ) (Y : Matrix (Fin q₀) (Fin q₀) ℂ) :
    ∃ t, (f₁) (M.inclusion t) = unitaryBlockDiagonal X Y := by
  let O := C.unitaryCut hD V S hg a
  let x := (f₁).symm (unitaryBlockDiagonal X Y)
  let y : L₀ := ⟨θ x.val,O.cartan_block x.val x.property⟩
  have hx : (f₁) x = unitaryBlockDiagonal X Y := (f₁).apply_symm_apply _
  have he : y = x := by
    apply (f₁).injective
    change (f₁) y = (f₁) x
    rw [C.component_theta V S hg a ha x y rfl,hx,S.component_fixed]
  have hh : x.val ∈ P.k := (cartan_compact_iff_complexTheta_fixed P _).mpr
    (congrArg Subtype.val he)
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hh
  obtain ⟨D',h⟩ := hh
  change P.inclusion D' = x.val at h
  have hm : D' ∈ (U₁) := by
    change P.inclusion D' ∈ (L₀)
    rw [h]
    exact x.property
  obtain ⟨t,ht⟩ := (O.tangent_iff K V.realAdjoint hk D').mpr hm
  have ht' : M.inclusion t = x := Subtype.ext ((hi t).trans (by rw [ht,h]))
  exact ⟨t,by rw [ht',hx]⟩

end StarCoordinates

end ClassicalFPP.SectionEight
