import AlgebraicFPP.Symplectic.QuaternionicPartitionRealProduct
import AlgebraicFPP.Symplectic.QuaternionicPartitionTangent
import AlgebraicFPP.Symplectic.QuaternionicPartitionInclusion
import AlgebraicFPP.Symplectic.QuaternionicRealComplement
import AlgebraicFPP.Symplectic.QuaternionicExchangeGeometry
import AlgebraicFPP.Symplectic.QuaternionicFactorAxes
import AlgebraicFPP.Symplectic.QuaternionicLowerParameter
import AlgebraicFPP.Symplectic.QuaternionicGradingRoots
import AlgebraicFPP.Symplectic.LeviProductCoordinates
import AlgebraicFPP.Symplectic.FactorInduction

/-! Direct products for the content parabolic. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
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
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

/-- The Levi of a proper cut is the direct product of the symplectic
group on the removed rows and the content Levi on the complementary
rows. The two tangent projections and the first Lie inclusion agree
with the original labelling. -/
theorem proper_factor_coordinates {p q : ℕ}
    (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i₀ : Fin p ⊕ Fin q) (S : Set ℝ) (hS : IsLowerSet S)
    {r t : ℕ} (b : Bool) (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) (he : RowAxes b e)
    (hsel : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
    (hn : ¬ Function.Surjective e)
    (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
    (k₀ : Fin r ⊕ Fin t)
    (hc : quaternionicContentCoordinates γ η = quaternionicContentCoordinates α β ∘ e)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P[p,q]) B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan (D[p,q]) Q)
    (ht : originalQuaternionicCartanEquiv p q C.compactGrading =
      quaternionicFullCartanParameter (signaturePlaneSign (Fin p) (Fin q))
        (signaturePlaneSign_square _ _) (LowerAxes.cut α β S)) :
    let d := Contents.lowerSelection α β γ η he hsel hc
    let D₀ := Contents.realization α β ha hb i₀
    let D₁ := Contents.realization γ η hγ hη k₀
    let U := quaternionicContentProperParabolic γ η hγ hη k₀
    ∃ (A l : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A)
      (_ : LieRing l) (_ : LieAlgebra ℂ l) (P₂ : GKCoordinates (ℂ ⊗[ℝ] A) l)
      (inst : P₂.Presentation), letI := inst
      ∃ (Γ : PairConjugation P₂)
        (E : LeviProductCoordinates (Q.leviPairConjugation C.realAdjoint)
          (quaternionicRealStructure r t) Γ),
        FactorAxes (A := A) C e E.coordinates ∧
          ∀ x : U.l, (d.inclusion D₀ D₁ x).val = (E.lie (x.val,0)).val := by
  obtain ⟨u,v,δ,ζ,hδ,hζ,⟨j⟩,⟨a⟩⟩ := AxisPartition.exists_partition ha hb hS he hsel hn
  obtain ⟨A,_,_,V,inst,hV⟩ := real_complement δ ζ hδ hζ j
  letI := inst
  have hQ : Q.grading.val = quaternionicDiagonalGrading (signaturePlaneSign (Fin p) (Fin q))
      (signaturePlaneSign_square _ _) (LowerAxes.cut α β S) := by
    have h := (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
    exact h.trans ((originalQuaternionicCartanEquiv_include p q C.compactGrading).symm.trans
      (congrArg Subtype.val ht))
  obtain ⟨φ,hφ⟩ := a.product_equiv hQ hV
  let Γ := V.leviPairConjugation (originalQuaternionicSymplecticCartanPair_real u v)
  refine ⟨A,↥V.l,_,_,_,_,V.leviPair,inferInstance,Γ,a.real_product hQ hV hφ,?_,?_⟩
  · exact a.factor_axes hQ hV C φ (a.product_identifies hQ hV hφ)
  · intro x
    exact a.join_first α β ha hb i₀ γ η hγ hη k₀
      (Contents.lowerSelection α β γ η he hsel hc) rfl hc x

end ClassicalFPP.SectionFive
