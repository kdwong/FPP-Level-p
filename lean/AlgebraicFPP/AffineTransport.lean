import ClassicalFPP.PairProducts
import ClassicalFPP.RationalPointSeparation

/-! Transport of affine families to a fixed compact representation. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option autoImplicit false
set_option maxHeartbeats 570000

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

/-- The compact module is fixed and the transported Lie action depends
affinely on the complex parameter. The constant action is the given one. -/
def HasAffineMotion (S : Representations.{u} P) (M : ℂ → Representations.{u} P) : Prop :=
  ∃ (E : ∀ t, S.V ≃ₗ[ℂ] (M t).V) (a : g → Module.End ℂ S.V),
    (∀ t, (E t).toLinearMap.rTensor B ∘ₗ S.coact = (M t).coact ∘ₗ (E t).toLinearMap) ∧
    ∀ t A x, E t (S.action A x + t • a A x) = (M t).action A (E t x)

variable {S T : Representations.{u} P} {M N : ℂ → Representations.{u} P}

/-- Regular isomorphisms give injective compact maps on the two
constant spaces intertwining the transported actions. -/
theorem HasAffineMotion.transport_iso
    (hS : S.HasAffineMotion M) (hT : T.HasAffineMotion N)
    (hB : AlgebraicPointsSeparate B)
    (D : Set ℂ) (h : ∀ t ∈ D, Nonempty (M t ≅ N t)) :
    ∃ (a : g → Module.End ℂ S.V) (b : g → Module.End ℂ T.V),
      ∀ t ∈ D, ∃ F : S.V →ₗ[ℂ] T.V, Function.Injective F ∧
        F.rTensor B ∘ₗ S.coact = T.coact ∘ₗ F ∧
        ∀ A x, F (S.action A x + t • a A x) = T.action A (F x) + t • b A (F x) := by
  obtain ⟨E, a, hE, hA⟩ := hS
  obtain ⟨G, b, hG, hC⟩ := hT
  refine ⟨a, b, ?_⟩
  intro t ht
  obtain ⟨e⟩ := h t ht
  let f := linearMap e.hom
  let F := (G t).symm.toLinearMap.comp (f.comp (E t).toLinearMap)
  have he (x : S.V) : G t (F x) = f (E t x) := (G t).apply_symm_apply _
  refine ⟨F, ?_, ?_, ?_⟩
  · exact (G t).symm.injective.comp ((injective_of_mono e.hom).comp (E t).injective)
  · refine colinear_of_algebraicPoints hB (c := S.coaction) (d := T.coaction) F ?_
    intro k x
    have h₁ : atPoint k (M t).coaction (E t x) = E t (atPoint k S.coaction x) :=
      atPoint_natural k (c := S.coaction) (d := (M t).coaction) (E t).toLinearMap (hE t) x
    have h₂ : atPoint k (N t).coaction (G t (F x)) = G t (atPoint k T.coaction (F x)) :=
      atPoint_natural k (c := T.coaction) (d := (N t).coaction) (G t).toLinearMap (hG t) (F x)
    apply (G t).injective
    rw [he, ← h₁, ← h₂, he]
    exact (atPoint_natural k (c := (M t).coaction) (d := (N t).coaction) f
      (morphism_intertwines e.hom).2.symm (E t x)).symm
  · intro A x
    apply (G t).injective
    rw [he, hA, hC, he]
    exact (morphism_intertwines e.hom).1 A (E t x)

end ClassicalFPP.Representations
