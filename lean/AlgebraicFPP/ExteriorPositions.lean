import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.ExteriorCartan
import ClassicalFPP.SectionSevenCoveredFactor
import ClassicalFPP.SectionSixProposition62

/-! A product decomposition attached to a single selected module
determines all the changes of compact type in the first factor.
The ordinary product and a central quotient use the same weight
comparison. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP
open SectionSeven SectionSix SectionFive SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
open private ClassicalFPP.compactType_eq_of_action_eq from ClassicalFPP.CompactTypeDescent

namespace ExteriorCartan

set_option maxHeartbeats 280000 in
private theorem lift_cancel {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)) (T : CompactType A)
    (hs : letI := corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom T.action
          Nontrivial (Fin T.dim → ℂ) ∧ ∀ S : TauCeti.Subcomodule ℂ B (Fin T.dim → ℂ),
            S = ⊥ ∨ S = ⊤) :
    liftedType Φ.toBialgHom.toCoalgHom Φ.injective
      ⟨T.dim,corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom T.action,hs⟩ = T := by
  let U : LeviCompactType B :=
    ⟨T.dim,corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom T.action,hs⟩
  let τ := U.corestrict Φ.toBialgHom.toCoalgHom Φ.injective
  exact ClassicalFPP.compactType_eq_of_action_eq T τ.action τ.simple
    (corestrictRationalComodule_equiv_cancel Φ.symm T.action)

theorem lift_product (Φ : B ≃ₐc[ℂ] Bprod) (T : CompactType (A₁ ⊗[ℝ] A₂)) :
    liftedType Φ.toBialgHom.toCoalgHom Φ.injective (productLeviCompactType Φ T) = T :=
  lift_cancel Φ T (productLeviCompactType Φ T).simple

variable {g₁ g₂ : Type}
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {η ν ψ : Dual ℂ D.h}
  {h23 : ABPTV.Theorem23Statement P} {δ τ : CompactType A₁}
  (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hη : I.weight = η)
  (real₁ : CompactRealization γ₁) (real₂ : CompactRealization γ₂) (irr : W.IsIrreducible)
  (occ : σ.Occurs W.coaction)

include real₁ real₂ irr occ hμ hη in
theorem ordinary_position
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing J W)
    (S : ExteriorCartan C L.coordinates.toBialgHom σ ((I.selectedLevi h23).lowestWeight - ν))
    (hδ : S.FirstHighest δ ν) (hτ : S.FirstHighest τ ψ) :
    ResidualPosition D X μ η (ψ - ν) h23 γ₁ J δ τ := by
  obtain ⟨ε₁,s₁,_,_⟩ := real₁
  obtain ⟨ε₂,s₂,hc,hr⟩ := real₂
  obtain ⟨U,hU⟩ := exists_rationalProductCompactType ε₁ ε₂ s₁ s₂ δ σ
  obtain ⟨T,hT⟩ := exists_rationalProductCompactType ε₁ ε₂ s₁ s₂ τ σ
  refine .product I hμ hη L ⟨ε₂,s₂,hc,hr⟩ irr σ occ U T hU hT ?_ ?_
  · have hu := S.tensor_highest hδ L.coordinates.injective
      (productLeviCompactType L.coordinates U) (by rw [lift_product]; exact hU)
    rw [add_comm ν, sub_add_cancel] at hu
    let Z := I.selectedLevi h23
    let T₀ := productLeviCompactType L.coordinates U
    let _ := T₀.action
    let _ := Z.lowestType.action
    obtain ⟨f,hf⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight
      Z.lowestType.simple T₀.simple _ Z.lowest.2.1 hu
    exact leviCompactType_isotypic_le_of_type_surjection Z.lowestType T₀ Z.inducing
      ⟨f.toLinearMap,hf⟩ f.surjective
  have ht := S.tensor_highest hτ L.coordinates.injective
    (productLeviCompactType L.coordinates T) (by rw [lift_product]; exact hT)
  rwa [show ψ + ((I.selectedLevi h23).lowestWeight - ν) =
    (I.selectedLevi h23).lowestWeight + (ψ - ν) by abel] at ht

include real₁ real₂ irr occ hμ hη in
theorem covered_position
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing J W)
    (S : ExteriorCartan C L.map.coordinates σ ((I.selectedLevi h23).lowestWeight - ν))
    (hδ : S.FirstHighest δ ν) (hτ : S.FirstHighest τ ψ)
    (h₀ : δ.Occurs J.coaction) (h₁ : τ.Occurs J.coaction) :
    SpinPosition D X μ η (ψ - ν) h23 γ₁ J δ τ := by
  obtain ⟨U,_,hU⟩ := L.product_type real₁ real₂ h₀ occ
  obtain ⟨T,_,hT⟩ := L.product_type real₁ real₂ h₁ occ
  have hu := S.tensor_highest hδ L.map.injective U hU
  rw [add_comm ν,sub_add_cancel] at hu
  refine .cover I hμ hη L real₂ irr σ occ T ?_ hT ?_
  · exact same_lifted_product hu (I.selectedLevi h23).lowest.2.1 hU
  have ht := S.tensor_highest hτ L.map.injective T hT
  rwa [show ψ + ((I.selectedLevi h23).lowestWeight - ν) =
    (I.selectedLevi h23).lowestWeight + (ψ - ν) by abel] at ht

end ExteriorCartan
end ClassicalFPP
