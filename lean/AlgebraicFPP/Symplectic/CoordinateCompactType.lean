import AlgebraicFPP.Symplectic.CoordinateCompact
import ClassicalFPP.CompactTypeInflation
import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.ProductRationalHighestWeights

/-! Highest weights in isomorphic compact Cartans. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B


namespace SectionTen.Identifies

variable {a : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)} {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (u : Identifies P.pairCoordinates S.pairCoordinates a j)

local notation "changeType" => corestrictCompactType a.toBialgHom.toCoalgHom a.injective

theorem type_action (τ : CompactType A) (Y : S.k) (v : Fin τ.dim → ℂ) :
    compactRationalLieAction S (changeType τ).action Y v =
      compactRationalLieAction P τ.action (u.compactLie Y) v := by
  have h := transportedRationalCoaction_tangent τ.action a.toBialgHom
    ((compactTangentEquiv S).symm Y) v
  rw [u.compact_tangent] at h
  exact h

theorem pull_highest (D : CompactWeightData P) (E : CompactWeightData S)
    (F : E.h ≃ₗ[ℂ] D.h)
    (hf : ∀ T : E.h, u.compactLie T.val = (F T).val)
    (hp : (positiveRootSubalgebra E.h E.positiveElement).map u.compactLie.toLieHom =
      positiveRootSubalgebra D.h D.positiveElement)
    (τ : CompactType A) (μ : Module.Dual ℂ D.h) (ν : Module.Dual ℂ E.h)
    (ht : ∀ T, μ (F T) = ν T) :
    E.IsHighestWeight (changeType τ) ν ↔ D.IsHighestWeight τ μ := by
  rw [isHighestWeight_iff_compactRationalLieAction,isHighestWeight_iff_compactRationalLieAction]
  constructor
  · rintro ⟨v,hv,hT,hY⟩
    refine ⟨v,hv,?_,?_⟩
    · intro T
      obtain ⟨t,rfl⟩ := F.surjective T
      rw [ht,← hf,← u.type_action]
      exact hT t
    · intro Y
      have h := (le_of_eq hp.symm) Y.property
      obtain ⟨x,hx,he⟩ := h
      have hy : u.compactLie x = Y.val := he
      rw [← hy,← u.type_action]
      exact hY ⟨x,hx⟩
  · rintro ⟨v,hv,hT,hY⟩
    refine ⟨v,hv,?_,?_⟩
    · intro T
      rw [u.type_action,hf,hT,ht]
    · intro Y
      rw [u.type_action]
      exact hY ⟨u.compactLie Y.val,by rw [← hp]; exact ⟨Y.val,Y.property,rfl⟩⟩

theorem exists_type (a : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)) (σ : CompactType B) : ∃ τ : CompactType A, corestrictCompactType a.toBialgHom.toCoalgHom a.injective τ = σ := by
  refine ⟨corestrictCompactType a.symm.toBialgHom.toCoalgHom a.symm.injective σ,?_⟩
  cases σ with
  | mk n d s =>
    have he : corestrictRationalComodule a.toBialgHom.toCoalgHom
        (corestrictRationalComodule a.symm.toBialgHom.toCoalgHom d) = d :=
      corestrictRationalComodule_equiv_cancel a.symm d
    simp only [corestrictCompactType,he]

end SectionTen.Identifies
end ClassicalFPP
