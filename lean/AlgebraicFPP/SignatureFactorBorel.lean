import ClassicalFPP.RationalCompactCompleteReducibility
import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmallPresentation
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.OrthogonalCompactNorm

/-! A compatible Borel on each nontrivial retained orthogonal factor. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J₀" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "E₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

include hθ hD in
theorem signature_factor_borel [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (he : ε ≤ 1) (hd : δ ≤ 1) (hn : 2 < Fintype.card (J₀))
    (hN : D.HasKillingNorm) (hP : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (_ : Q.ambientPair.Presentation),
      Nonempty (BottomLayerCartan D Q) := by
  have hc : 0 < Fintype.card (Fin a ⊕ Fin b) := by
    simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hn ⊢
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hc
  let H := (E₀).symm (fun _ ↦ 1)
  have hH : H.val.val ≠ 0 := by
    intro h
    have h' : H = 0 := Subtype.ext (Subtype.ext h)
    have h₁ : (E₀) H = fun _ ↦ 1 := (E₀).apply_symm_apply _
    rw [h',map_zero] at h₁
    exact zero_ne_one (congrFun h₁ i)
  letI : Nontrivial (ℂ ⊗[ℝ] g₀) := ⟨H.val.val,0,hH⟩
  obtain ⟨_,Q,_,⟨C⟩⟩ := D.fundamental_bottom hN hk hP
  exact ⟨_,_,_,Q,ABPTV.leviGroupPresentation Q C.levi_isLinearlyReductive,⟨C⟩⟩

end ClassicalFPP.SectionSix
