import AlgebraicFPP.Symplectic.QuaternionicFactorAxes
import AlgebraicFPP.Symplectic.CompactLeviPositiveTest
import AlgebraicFPP.Symplectic.CompactFactorPositive

/-! Positive compact roots in the product Levi of the selected axes. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionThree.CompactFactors
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
  {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}

local notation "ι" => (compactTangentEquiv (P[r,t])).symm
local notation "T₀" => AlgebraicGroupLieAlgebra ℂ B


namespace LowerAxes

private local instance (u v : ℕ) : IsKilling ℂ (P[u,v]).k :=
  originalQuaternionicCompact_isKilling u v

/-- A positive root vector either lies in the kernel of the retained
projection or belongs to the positive subalgebra of the retained factor
and has zero complementary projection. -/
theorem kill_on_positive (he : RowAxes b e)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A))) (h : FactorAxes (A := A) C e φ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (f : T₀ →ₗ[ℂ] V)
    (h₀ : ∀ X, Q.ambientPair.inclusion X ∈
      (positiveRootSubalgebra (D[p,q]).h (D[p,q]).positiveElement).map (P[p,q]).k.incl →
      first φ X = 0 → f X = 0)
    (h₁ : ∀ X, compactTangentEquiv (P[r,t]) (first φ X) ∈
      positiveRootSubalgebra (D[r,t]).h (D[r,t]).positiveElement →
      second φ X = 0 → f X = 0) :
    ∀ X, Q.ambientPair.inclusion X ∈
      (positiveRootSubalgebra (D[p,q]).h (D[p,q]).positiveElement).map (P[p,q]).k.incl →
      f X = 0 := by
  obtain ⟨H,H₁,T,hH,hH₁,hi,ht,hs⟩ := common_grading C he φ h
  refine C.positive_test H hH f ?_
  intro X χ hx hχ hX
  by_cases hz : first φ X = 0
  · exact h₀ X hx hz
  let L := compactTangentEquiv (P[r,t])
  let i := L.toLieHom.comp (first φ)
  have hi' : i (C.tangent H) = H₁.val := (congrArg L hi).trans (L.apply_symm_apply _)
  have hn : i X ≠ 0 := fun heq ↦ hz (L.injective (heq.trans (map_zero L).symm))
  obtain ⟨hp,hj⟩ := positive_projection (D[r,t]).h H₁ i (second φ)
    C.tangent H T hi' (congrArg L ht) hs X χ hχ hX hn
  rw [hH₁] at hp
  exact h₁ X hp hj

end LowerAxes
end ClassicalFPP.SectionFive
