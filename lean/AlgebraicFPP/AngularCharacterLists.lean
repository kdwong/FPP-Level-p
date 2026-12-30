import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOrderedFactors
import AlgebraicFPP.HermitianBlockExponents

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {I L J : Type} [Fintype I] {a : I → L} {u : I → ℝ}
  {kind : L → FactorKind} {Λ t : J → ℝ}

/-- A property of the actual ordered factors, such as the signature
comparison, is preserved when the lists are expressed on the positions
of the full Cartan. The Hermitian modules supply the sign symmetries. -/
theorem angular_character_lists
    (C : Set.range a → Factor → Prop)
    (h : ∀ k : Set.range a, ∃ (n : ℕ) (e : Fin (n+1) ≃ {i // a i = k.val})
      (ho : Antitone (fun j ↦ u (e j).val))
      (hJ : HasHermitianRow (kind k.val) (fun j ↦ u (e j).val)),
      C k ⟨kind k.val,n,fun j ↦ u (e j).val,ho,hJ.reversal ho⟩)
    (S : SymmetricExponents a u → AngularLists a u kind Λ t) :
    ∃ hsym : SymmetricExponents a u, ∀ k, C k ((S hsym).data.factor k) := by
  have hF : HasHermitianFactors a kind u := by
    intro k
    obtain ⟨n,e,ho,hJ,_⟩ := h k
    exact ⟨n,e,ho,hJ⟩
  let hsym := HasHermitianFactors.symmetric a kind u hF
  refine ⟨hsym,fun k ↦ ?_⟩
  obtain ⟨n,e,ho,hJ,hc⟩ := h k
  let B : OrderedExponents a u k := ⟨n,e,ho,hJ.reversal ho⟩
  change C k (((S hsym).ordered k).factor (kind k.val))
  rw [OrderedExponents.factor_unique _ _ B]
  exact hc

end ClassicalFPP.SectionNine
