import ClassicalFPP.SectionEightRetainedTangent
import AlgebraicFPP.ExteriorLine
import AlgebraicFPP.LeviCompactFactors

/-! The determinant line in the residual representation, obtained by restricting the selected type. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t ε : ℤ}

local notation "S" => Sites.ofWeight m hm hp
local notation "S₀" => scalarSites d t
variable {A g A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d)

namespace Retains

variable (L : Retains (Sites.ofWeight m hm hp) d t)
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  {A₂ B : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  {U : BottomLayerCartan D Q} {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂} {ζ : Module.Dual ℂ D.h}

open SectionFour RationalComodule TauCeti.Comodule
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)
local notation "H₁" => L.compactRestriction C C₁
local notation "ι₁" => L.extendWeight C C₁

variable {g₂ : Type} [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] [P₁.pairCoordinates.Presentation]
  [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] {γ₂ : PairConjugation P₂}
  {γ₁ : PairConjugation P₁.pairCoordinates} {Γ : PairConjugation Q.leviPair}
  {J : Representations.{0} P₁.pairCoordinates} {W : Representations.{0} P₂}
  {Z : Representations.{0} Q.leviPair}
  (M : SectionSeven.LeviCover Γ γ₁ γ₂ Z J W)
  (k : SectionFive.CompactRealization γ₁) (m₂ : SectionFive.CompactRealization γ₂)
  (hD : D₁.HasKillingNorm)

include k m₂ hD in
/-- The two compact factors are obtained from the selected type itself.
The first factor has constant highest weight $t/2$. All compact highest
weights of this factor extend by zero to the complementary axes. -/
theorem compact_factors (θ : LeviCompactType B) (ho : θ.Occurs Z.coaction)
    (η : Module.Dual ℂ D.h) (hη : U.IsLeviHighestWeight θ η)
    (hcoord : ∀ i, C.basis.repr η (L.index i) = (t:ℂ)/2)
    (V : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hV : ∀ Y, coordinateTangentMap M.map.coordinates (V Y) = Y)
    (hc : ∀ H, pr₁ (V (U.tangent H)) = P₁.compactTangentEquiv ((H₁) H).val)
    (hz : ∀ i, pr₂ (V (U.tangent (C.coords.symm (Pi.single (L.index i) 1)))) = 0) :
    ∃ (δ₁ : CompactType A₁) (σ : CompactType A₂),
      δ₁.Occurs J.coaction ∧ D₁.IsHighestWeight δ₁ (C₁.weight (fun _ ↦ t)) ∧
      σ.Occurs W.coaction ∧
      ∃ F : ExteriorCartan U M.map.coordinates σ (η - (ι₁) (C₁.weight (fun _ ↦ t))),
        ∀ (τ : CompactType A₁) (ξ : Module.Dual ℂ D₁.h),
          D₁.IsHighestWeight τ ξ → F.FirstHighest τ ((ι₁) ξ) := by
  obtain ⟨δ₁,σ,ht,h₁,h₂⟩ := M.compact_factors k m₂ θ ho
  obtain ⟨ξ,hξ⟩ := D₁.exists_highestWeight δ₁
  obtain ⟨a,F,hF⟩ := ExteriorCartan.from_lift (φ := M.map.coordinates) U σ V hV
  have hb := L.first_highest C C₁ F hD V hF hc δ₁ ξ hξ
  have he := U.leviHighestWeight_unique θ hη (F.tensor_highest hb M.map.injective θ ht)
  have ha : ∀ i, a (C.coords.symm (Pi.single (L.index i) 1)) = 0 :=
    L.exterior_zero C F (fun i ↦ by rw [hF]; exact hz i)
  have hx := L.determinant_weight C C₁ he hcoord ha
  subst ξ
  have he' : a = η - (ι₁) (C₁.weight (fun _ ↦ t)) := by
    rw [he,add_sub_cancel_left]
  subst a
  exact ⟨δ₁,σ,h₁,hξ,h₂,F,L.first_highest C C₁ F hD V hF hc⟩

end Retains
end ClassicalFPP.SectionEight
