import AlgebraicFPP.Symplectic.OrdinaryInterval
import AlgebraicFPP.Symplectic.InducingTypes

/-! Normalization of the two compact types on the inducing interval. -/

noncomputable section
open Langlands.HarishChandra
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryBlockDatum ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

namespace UnitarySignatureContext

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- Induction in stages with the compact picture of the interval and
the two simultaneous bottom-layer maps of Theorem 2.3. The form on
the inducing module is positive on a lowest vector. No choice of sign
for the ambient form occurs in the hypotheses. -/
def IntervalInduction : Prop :=
  ∀ (d : UnitaryBlockDatum p q) (hd : d.IsValid), ∀ a b r, a ≤ b → d.Flat a b r →
    (∃ S, d.Initial a b S) → ∃ L : InducingTypes,
      (∀ S, d.Initial a b S → ∀ i ∈ S, Nonempty (d.OrdinaryInterval a b r S i L.gram)) ∧
      ∀ H : (F.representation d).InvariantHermitianForm F.conjugation,
        H.toForm.Nondegenerate → ∀ i j, d.IsChainDirection a b (direction r) i j →
          d.lowestWeight.DirectionalStrict (direction r) i j → ∀ hτ,
          L.BottomLayer H.toForm (F.weightSpace d d.lowestWeight hd.2.2.2.2.2.2)
            (F.weightSpace d (d.lowestWeight.shift (direction r) i j) hτ)

theorem weightSpace_finite (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) : FiniteDimensional ℂ (F.weightSpace d μ hμ) := by
  refine (F.compactType μ hμ).isotypic_finite (F.representation d).coaction ?_
    ((F.representation d).admissible (F.harishChandra d hd))
  intro x y he
  apply (inferInstance : P.Presentation).separates
  exact he

theorem IntervalInduction.compact {F : UnitarySignatureContext P p q} (h : F.IntervalInduction) :
    F.CompactInductionInputs := by
  intro d hd a b r ab flat mov
  obtain ⟨L,pic,bl⟩ := h d hd a b r ab flat mov
  refine ⟨L.gram,?_,?_⟩
  · intro S hS i hi
    obtain ⟨J⟩ := pic S hS i hi
    exact J.picture
  intro H norm i j ends strict hτ
  letI := F.weightSpace_finite d hd (d.lowestWeight.shift (direction r) i j) hτ
  obtain ⟨_,_,hp⟩ := norm.2.2
  exact L.compare_indices H.toForm _ _ hp (bl H norm.1 i j ends strict hτ)

end UnitarySignatureContext
end ClassicalFPP
