import SharedGK.Modules.Basic
import AlgebraicFPP.CoverCartanHighest
import ClassicalFPP.SectionSevenProductDescent
import ClassicalFPP.LowestTypeShiftedNorm

/-! Comparison with an arbitrary compact type of a factor, holding the
exterior compact type fixed on the common covering group. -/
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

include k m in
theorem LeviCover.factor_cost_le
    (hi : Z.IsIrreducible) (lam : Dual ℂ Q.C.h) (hc : Q.HasLeviInfinitesimalCharacter Z lam)
    {θ : LeviCompactType B} {η μ : Dual ℂ D.h}
    (hθ : C.IsLeviLowest Z θ η) (hμ : μ = η + C.noncompactShift)
    {p : D.h →ₗ[ℂ] D₁.h} {ν : Dual ℂ D₁.h}
    {σ : CompactType A₂} (hσ : σ.Occurs W.coaction)
    (S : CoverCartan C D₁ M.map.coordinates p σ (η - ν.comp p))
    {τ : CompactType A₁} {w : Dual ℂ D₁.h}
    (ht : τ.Occurs J.coaction) (hw : D₁.IsHighestWeight τ w) :
    D.cost μ ≤ D.cost (μ + (w - ν).comp p) := by
  obtain ⟨T,hT,hprod⟩ := M.product_type k m ht hσ
  have hh := S.tensor_highest hw M.map.injective T hprod
  rw [show w.comp p + (η - ν.comp p) = η + (w - ν).comp p by
    rw [LinearMap.sub_comp]; abel] at hh
  have he := C.shifted_cost_sub_eq_levi_cost_sub Z hi lam hc θ T η _ hθ.2.1 hh hθ.1 hT
  rw [hμ,add_right_comm η C.noncompactShift,← sub_nonneg,he]
  exact sub_nonneg.mpr (hθ.2.2 T _ hT hh)

#print axioms LeviCover.factor_cost_le
end ClassicalFPP.SectionSeven
