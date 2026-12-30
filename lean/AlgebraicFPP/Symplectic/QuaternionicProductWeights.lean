import AlgebraicFPP.Symplectic.QuaternionicProjectedRoots
import AlgebraicFPP.Symplectic.CompactFactorVector
import ClassicalFPP.ProductRationalHighestWeights

/-! The compact highest-weight rule for the retained symplectic factor. -/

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

variable [Q.ambientPair.Presentation] {l : Type} [LieRing l] [LieAlgebra ℂ l]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A) l} [P₂.Presentation] {Γ : PairConjugation P₂}

/-- Fix a highest vector of an irreducible compact Levi type. Its equations
on the complementary factor have a nonzero simultaneous solution. Tensoring
this solution with any highest vector on the chosen axes changes precisely
the weights of these axes and preserves the highest-vector condition. -/
theorem product_weights (he : RowAxes b e)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A)))
    (real : CompactRealization Γ) (geom : FactorAxes (A := A) C e φ) :
    ProductWeights (A := A) C e φ := by
  intro θ ξ hθ
  obtain ⟨ε₁,s₁,_,_⟩ := quaternionicCompactRealization r t
  obtain ⟨ε₂,s₂,_,_⟩ := real
  obtain ⟨τ,σ,h⟩ := decompose φ ε₁ ε₂ s₁ s₂ θ
  obtain ⟨v,hv,hvT,hvN⟩ := hθ
  obtain ⟨w,hw,hw'⟩ := second_vector φ h v hv
  refine ⟨σ,?_⟩
  intro δ ν hδ η hr hs U hU
  obtain ⟨x,hx,hxT,hxN⟩ := (isHighestWeight_iff_compactRationalLieAction
    (D[r,t]) δ ν).mp hδ
  obtain ⟨u,hu,hu'⟩ := assemble φ hU x hx w hw
  let f := (tangent (productLeviCompactType φ U).action).toLinearMap.flip u
  refine ⟨u,hu,?_,?_⟩
  · refine replace_character (B[p,q]) (B[r,t]) e (f.comp C.tangent) u ξ η ν hr hs ?_ ?_
    · intro i
      refine hu' (C.tangent (B[p,q] (e i))) _ _ ?_ ?_
      · rw [geom.retained]
        exact hxT (B[r,t] i)
      · rw [geom.other,map_zero,LinearMap.zero_apply,zero_smul]
    · intro i hi
      refine hu' (C.tangent (B[p,q] i)) _ _ ?_ ?_
      · rw [geom.exterior i hi,map_zero,LinearMap.zero_apply,zero_smul]
      · exact hw' _ _ (geom.exterior i hi) (hvT _)
  · refine kill_on_positive C he φ geom f ?_ ?_
    · intro X hX hz
      have h₁ : tangent δ.action (first φ X) x = (0 : ℂ) • x := by
        rw [hz,map_zero,LinearMap.zero_apply,zero_smul]
      have h₂ := hw' X 0 hz ((hvN X hX).trans (zero_smul ℂ v).symm)
      exact (hu' X 0 0 h₁ h₂).trans (by rw [add_zero,zero_smul])
    · intro X hX hz
      have h₁ : tangent δ.action (first φ X) x = (0 : ℂ) • x := by
        rw [zero_smul]
        have hh := LinearMap.congr_fun (compactRationalLieAction_tangent
          (P[r,t]) δ.action (first φ X)) x
        exact hh.symm.trans (hxN ⟨_,hX⟩)
      have h₂ : tangent σ.action (second φ X) w = (0 : ℂ) • w := by
        rw [hz,map_zero,LinearMap.zero_apply,zero_smul]
      exact (hu' X 0 0 h₁ h₂).trans (by rw [add_zero,zero_smul])

end LowerAxes
end ClassicalFPP.SectionFive
