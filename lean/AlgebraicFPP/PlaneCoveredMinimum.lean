import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFactorComparison
import AlgebraicFPP.PlaneTailCost
import AlgebraicFPP.PlanePrefixNorm

/-! Minimum of the shifted compact norm on a retained mixed orthogonal summand. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [ρP : P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (D₁ : CompactWeightData P₁)
  {g₂ : Type} [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {γ₁ : PairConjugation P₁.pairCoordinates} {Γ : PairConjugation Q.leviPair}
  {J : Representations.{0} P₁.pairCoordinates} {W : Representations.{0} P₂}
  {Z : Representations.{0} Q.leviPair}
  (M : LeviCover Γ γ₁ γ₂ Z J W)
  (k : SectionFive.CompactRealization γ₁) (m : SectionFive.CompactRealization γ₂)

variable {a b r t : ℕ}
  {E : Basis (Fin a ⊕ Fin b) ℂ D.h} {F : Basis (Fin r ⊕ Fin t) ℂ D₁.h}
  {hr : r ≤ a} {ht : t ≤ b}
include k m in
theorem LeviCover.lowest_on_mixed_factor
    (hi : Z.IsIrreducible) (lam : Dual ℂ Q.C.h) (hc : Q.HasLeviInfinitesimalCharacter Z lam)
    {θ : LeviCompactType B} {η μ : Dual ℂ D.h}
    (hθ : C.IsLeviLowest Z θ η) (hμ : μ = η + C.noncompactShift)
    {p : D.h →ₗ[ℂ] D₁.h} {ν : Dual ℂ D₁.h}
    {σ : CompactType A₂} (hσ : σ.Occurs W.coaction)
    (S : CoverCartan C D₁ M.map.coordinates p σ (η - ν.comp p))
    {δ : CompactType A₀} (hδ : D.IsHighestWeight δ μ)
    (U : SpinTorus D E) (U₁ : SpinTorus D₁ F)
    (G : PlaneCoordinates D E) (G₁ : PlaneCoordinates D₁ F)
    (π : TailProjection E.dualBasis F.dualBasis p hr ht)
    (he : ∀ i, μ (E (tailSlots hr ht i)) = ν (F i))
    {τ : CompactType A₁} (ho : τ.Occurs J.coaction) (hw : D₁.IsHighestWeight τ ν) :
    D₁.IsLowest J.coaction τ := by
  refine ⟨ho,ν,hw,fun τ' w hw' ha ↦ ?_⟩
  have hn := M.factor_cost_le C D₁ k m hi lam hc hθ hμ hσ S hw' ha
  exact π.cost_le G.shift G₁.shift G.norm G₁.norm (U.real_highest hδ) (U₁.real_highest ha)
    (by simpa only [Basis.dualBasis_repr] using he) hn

#print axioms LeviCover.lowest_on_mixed_factor
end ClassicalFPP.SectionSeven
