import AlgebraicFPP.HCForms
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.CanonicalProductHarishChandra
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ParabolicInflation
import TauCeti.Algebra.Coalgebra.Comodule.Cat

noncomputable section
open Langlands.HarishChandra

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

private theorem inverse_transport_colinear {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
    {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ C V) (E : U ≃ₗ[ℂ] V) :
    (E.symm.toLinearMap.rTensor C).comp c.coact =
      (transport c E).coact.comp E.symm.toLinearMap := by
  let _ := c
  let _ := transport c E
  let I := TauCeti.ComoduleCat.isoOfLinearEquiv (R := ℂ) (C := C)
    (M := TauCeti.ComoduleCat.of ℂ C U) (N := TauCeti.ComoduleCat.of ℂ C V)
    E (transportHom c E).map_coact
  exact I.inv.map_coact

variable {A₁ A₂ g h G H : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  (P : CartanPair A₁ g) [ρ₁ : P.pairCoordinates.Presentation] (Q : CartanPair A₂ h) [ρ₂ : Q.pairCoordinates.Presentation]
  [ρ : (productCartanPair P Q).pairCoordinates.Presentation]


/-- The linear isomorphism on tensor factors is colinear as soon as
it intertwines two separating families of compact points. -/
private theorem rationalTensorHom
    {U V W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) W)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (J : U ⊗[ℂ] V ≃ₗ[ℂ] W)
    (hK : ∀ k l u v, J (atPoint (ε₁ k).ofConv c₁ u ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv c₂ v) =
      atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k,l)).ofConv c (J (u ⊗ₜ[ℂ] v))) :
    letI := productRationalTensor c₁ c₂
    letI := c
    ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) W, ∀ w, F w = J w := by
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let d := productRationalTensor c₁ c₂
  let _ := d
  let _ := c
  let f : Representation.IntertwiningMap ((pointRepresentation d).comp ε)
      ((pointRepresentation c).comp ε) := ⟨J.toLinearMap, by
    rintro ⟨k, l⟩
    apply TensorProduct.ext'
    intro u v
    change J (atPoint (ε (k, l)).ofConv d (u ⊗ₜ[ℂ] v)) =
      atPoint (ε (k, l)).ofConv c (J (u ⊗ₜ[ℂ] v))
    have ht := productRationalTensor_atPoint c₁ c₂ (ε (k, l)).ofConv u v
    rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
    rw [ht]
    exact hK k l u v⟩
  let F := (restrictionHomEquiv ε (productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂)
    d c).symm f
  exact ⟨F,fun _ ↦ rfl⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original irreducible product Harish--Chandra module is rationally
isomorphic to a tensor product of irreducible Harish--Chandra factors.
The same rational isomorphism intertwines the full Lie algebra actions. -/
theorem originalProduct_harishChandra_tensor_decomposition
    (X : HC.{u} ρ.pair) (hX : (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).IsIrreducible)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z, Continuous fun l => (ε₂ l).ofConv z) :
    ∃ (Y₁ : HC.{u} ρ₁.pair) (Y₂ : HC.{u} ρ₂.pair),
      (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).IsIrreducible ∧ (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).IsIrreducible ∧
      letI := productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).coaction
      letI := (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.obj.V ⊗[ℂ] Y₂.obj.V) X.obj.V,
        Function.Bijective F ∧
        ∀ Z T u v, F (Y₁.obj.lieAction Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Y₂.obj.lieAction T v) =
          X.obj.lieAction ((productComplexificationLieEquiv g h).symm (Z, T))
            (F (u ⊗ₜ[ℂ] v)) := by
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  have hp : E.symm.toLieHom.comp R.inclusion = (productCartanPair P Q).inclusion := rfl
  have ha := inverse_transport_colinear (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    R.adjoint E.toLinearEquiv
  let Z := Representations.inflate (P := R) (Q := (productCartanPair P Q).pairCoordinates) E.symm.toLieHom hp ha (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X)
  have hZc : Z.coaction = (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction :=
    Representations.inflate_coaction (P := R) (Q := (productCartanPair P Q).pairCoordinates) E.symm.toLieHom hp ha
      (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X)
  have hadm : HasFiniteMultiplicities Z.coaction := by
    rw [hZc]
    exact (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).admissible
      (ABPTV.inCoordinates_hc (P := (productCartanPair P Q).pairCoordinates) ρ X)
  have hZ : Z.IsIrreducible := by
    unfold Representations.IsIrreducible
    rw [hZc]
    refine ⟨hX.1, fun S hS => hX.2 S ?_⟩
    intro Y v hv
    obtain ⟨Y', rfl⟩ := E.symm.surjective Y
    exact hS Y' v hv
  obtain ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, J, hK, hL⟩ :=
    canonicalProduct_harishChandra_tensor_decomposition P.pairCoordinates Q.pairCoordinates
      Z hZ hadm ε₁ ε₂ h₁ h₂ hc₁ hc₂
  rw [hZc] at hK
  let Y₁' : HC.{u} ρ₁.pair := ⟨Y₁, Y₁.isHC_iff.mpr hHC₁⟩
  let Y₂' : HC.{u} ρ₂.pair := ⟨Y₂, Y₂.isHC_iff.mpr hHC₂⟩
  obtain ⟨F,hF⟩ := rationalTensorHom Y₁.coaction Y₂.coaction
    (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction ε₁ ε₂ h₁ h₂ J hK
  refine ⟨Y₁', Y₂', hI₁, hI₂, F, ?_, ?_⟩
  · exact (show (⇑F) = (⇑J) from funext hF).symm ▸ J.bijective
  · intro Z T u v
    rw [hF,hF]
    exact hL Z T u v

end ClassicalFPP
