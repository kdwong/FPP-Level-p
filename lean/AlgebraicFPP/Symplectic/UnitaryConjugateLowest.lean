import AlgebraicFPP.Symplectic.ConjugateHighest
import AlgebraicFPP.Symplectic.ConjugateOccurrence
import ClassicalFPP.PairHermitianDualFunctor
import ClassicalFPP.SectionFourActualUnitaryWitness
import ClassicalFPP.UnitaryBlockCharacters

/-! The conjugate of a module has precisely the contragredients of its lowest types. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

open WithConv RationalComodule UnitaryBlockDatum

private theorem reversed_row_cost {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, (-f i.rev + (n : ℝ) - 1 - 2 * (i : ℕ)) ^ 2) =
      ∑ i : Fin n, (f i + (n : ℝ) - 1 - 2 * (i : ℕ)) ^ 2 := by
  rw [← Equiv.sum_comp (@Fin.revPerm n) (fun i ↦ (f i + (n : ℝ) - 1 - 2 * (i : ℕ)) ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i.rev.val : ℝ) + i.val + 1 = n := by
    exact_mod_cast (show i.rev.val + i.val + 1 = n by rw [Fin.val_rev]; omega)
  rw [Fin.revPerm_apply, ← neg_sq (f i.rev + (n : ℝ) - 1 - 2 * i.rev.val)]
  congr 1
  linarith

theorem UnitaryBlockDatum.contragredient_cost (μ : UnitaryWeight p q) :
    (contragredient μ).cost = μ.cost :=
  congrArg₂ (· + ·) (reversed_row_cost μ.top) (reversed_row_cost μ.bottom)

namespace UnitaryMatrixCoordinates
variable (C : UnitaryMatrixCoordinates F)
  (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (std : C.IsStandard)
  (uniq : ∀ (τ δ : CompactType A) (μ : UnitaryWeight p q),
    C.compact.HasHighestWeight τ μ → C.compact.HasHighestWeight δ μ →
    CompactTypesEquivalent τ δ)

include std uniq

theorem conjugate_occurs (X : Representations.{0} P) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral) (hν : (contragredient μ).IsDominantIntegral) :
    (F.compactType μ hμ).Occurs X.coaction ↔
      (F.compactType (contragredient μ) hν).Occurs
        (X.conjugateModule F.conjugation sep).coaction := by
  let γ := F.conjugation.coordinate
  let τ := F.compactType μ hμ
  let δ := F.compactType (contragredient μ) hν
  obtain ⟨f,hf⟩ := uniq (τ.conjugated γ sep) δ _
    (C.conjugate_highest sep (std.1.1 _ hμ)) (std.1.1 _ hν)
  let a := CompactType.vectorConjugation τ.dim
  apply CompactType.occurs_iff_of_semilinear γ sep (a.trans f) (ConjugateSpace.of X.V)
  · intro k u
    change atPoint k.ofConv δ.action (f.toLinearMap (a u)) =
      f.toLinearMap (a (atPoint (γ.point k).ofConv τ.action u))
    rw [atPoint_natural k.ofConv f.toLinearMap hf.symm]
    exact congrArg f.toLinearMap (τ.conjugated_atPoint γ sep k u)
  intro k v
  rw [Representations.conjugateModule_coaction]
  exact conjugateCoaction_atPoint γ X.coaction sep k v

theorem conjugate_lowest (X : Representations.{0} P) (μ : UnitaryWeight p q)
    (hl : F.IsLowestOnModule X μ) :
    F.IsLowestOnModule (X.conjugateModule F.conjugation sep) (contragredient μ) := by
  obtain ⟨hμ,hocc,hmin⟩ := hl
  have hν := contragredient_dominant hμ
  refine ⟨hν,(C.conjugate_occurs sep std uniq X μ hμ hν).mp hocc,?_⟩
  intro ω hω h
  obtain ⟨η,rfl⟩ := (@contragredient_involutive p q).surjective ω
  have hη : η.IsDominantIntegral := by
    simpa only [contragredient_involutive η] using contragredient_dominant hω
  rw [contragredient_cost,contragredient_cost]
  exact hmin η hη ((C.conjugate_occurs sep std uniq X η hη hω).mpr h)

end UnitaryMatrixCoordinates
end ClassicalFPP
