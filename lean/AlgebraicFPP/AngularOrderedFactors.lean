import SharedGK.Modules.Basic
import AlgebraicFPP.AngularLists

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {I L : Type} [Fintype I] {a : I → L} {u : I → ℝ}

private theorem factor_eq (d : FactorKind) {n : ℕ} (x y : Fin (n+1) → ℝ)
    (hx : Antitone x) (hy : Antitone y)
    (sx : ∀ i, x i.rev = -x i) (sy : ∀ i, y i.rev = -y i) (he : x = y) :
    Factor.mk d n x hx sx = Factor.mk d n y hy sy := by
  subst y
  rfl

/-- A decreasing enumeration of a given degree determines the same
ordered factor, independently of how repeated entries are indexed. -/
theorem OrderedExponents.factor_unique {k : Set.range a} (d : FactorKind)
    (A B : OrderedExponents a u k) : A.factor d = B.factor d := by
  rcases A with ⟨n,e,he,hse⟩
  rcases B with ⟨m,f,hf,hsf⟩
  have heq : n+1 = m+1 := by
    simpa using Fintype.card_congr (e.trans f.symm)
  have hnm : n = m := Nat.add_right_cancel heq
  subst m
  apply factor_eq
  let x : Fin (n+1) → ℝ := fun i ↦ u (e i).val
  let ρ := f.trans e.symm
  have hr : x ∘ ρ = fun i ↦ u (f i).val := by
    funext i
    simp only [x, ρ, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hl : Antitone (x ∘ Equiv.refl _) := he
  have hρ : Antitone (x ∘ ρ) := hr.symm ▸ hf
  exact (Tuple.unique_antitone hl hρ).trans hr

end ClassicalFPP.SectionNine
