import ClassicalFPP.CanonicalProductHarishChandra
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ParabolicInflation
import TauCeti.Algebra.Coalgebra.Comodule.Cat

noncomputable section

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

variable {A₁ A₂ g h G H W : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [AddCommGroup W] [Module ℂ W]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original irreducible product Harish--Chandra module is rationally
isomorphic to a tensor product of irreducible Harish--Chandra factors.
The same rational isomorphism intertwines the full Lie algebra actions. -/
theorem originalProduct_harishChandra_tensor_decomposition
    (X : HarishChandraAction (productCartanPair P Q) W) (hX : X.IsIrreducible)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z, Continuous fun l => (ε₂ l).ofConv z) :
    ∃ (U V : ModuleCat.{u} ℂ) (Y₁ : HarishChandraAction P U) (Y₂ : HarishChandraAction Q V),
      Y₁.IsIrreducible ∧ Y₂.IsIrreducible ∧
      letI := productRationalTensor Y₁.compactAction Y₂.compactAction
      letI := X.compactAction
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) W,
        Function.Bijective F ∧
        ∀ Z T u v, F (Y₁.lieAction Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Y₂.lieAction T v) =
          X.lieAction ((productComplexificationLieEquiv g h).symm (Z, T))
            (F (u ⊗ₜ[ℂ] v)) := by
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  have hp : E.symm.toLieHom.comp R.inclusion = (productCartanPair P Q).inclusion := rfl
  have ha := inverse_transport_colinear (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    R.adjoint E.toLinearEquiv
  let Z := GKModule.inflate E.symm.toLieHom hp ha X.toGKModule
  have hZ : Z.IsIrreducible := by
    refine ⟨hX.1, fun S hS => hX.2 S ?_⟩
    intro Y v hv
    obtain ⟨Y', rfl⟩ := E.symm.surjective Y
    exact hS Y' v hv
  obtain ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, J, hK, hL⟩ :=
    canonicalProduct_harishChandra_tensor_decomposition P.pairCoordinates Q.pairCoordinates
      Z hZ X.admissible ε₁ ε₂ h₁ h₂ hc₁ hc₂
  let Y₁' : HarishChandraAction P Y₁.V :=
    ⟨Y₁.coaction, Y₁.action, hHC₁⟩
  let Y₂' : HarishChandraAction Q Y₂.V :=
    ⟨Y₂.coaction, Y₂.action, hHC₂⟩
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let d := productRationalTensor Y₁.coaction Y₂.coaction
  let _ := d
  let _ := X.compactAction
  let f : Representation.IntertwiningMap ((pointRepresentation d).comp ε)
      ((pointRepresentation X.compactAction).comp ε) := ⟨J.toLinearMap, by
    rintro ⟨k, l⟩
    apply TensorProduct.ext'
    intro u v
    change J (atPoint (ε (k, l)).ofConv d (u ⊗ₜ[ℂ] v)) =
      atPoint (ε (k, l)).ofConv X.compactAction (J (u ⊗ₜ[ℂ] v))
    have ht := productRationalTensor_atPoint Y₁.coaction Y₂.coaction (ε (k, l)).ofConv u v
    rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
    rw [ht]
    exact hK k l u v⟩
  let F := (restrictionHomEquiv ε (productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂)
    d X.compactAction).symm f
  refine ⟨Y₁.V, Y₂.V, Y₁', Y₂', hI₁, hI₂, F, J.bijective, ?_⟩
  exact hL

end ClassicalFPP
