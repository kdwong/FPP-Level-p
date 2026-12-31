import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCoupledActions

/-! Comparison of the compact and infinitesimal actions before and
after grouping the equal positive exponents. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K H g l : Type} [Group K] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : l →ₗ⁅ℂ⁆ End ℂ Y}
    {Γ : Set (ℤˣ × End ℂ W)}

/-- The full general linear representation, before the restriction
on determinants. The hypotheses apply only to this linear factor. -/
structure Full (T : Orientation χ ρ) (π : g →ₗ⁅ℂ⁆ End ℂ V) : Prop where
  simple : JointlyIrreducible ρ π
  scalar : ScalarEndomorphisms ρ π
  invariant : ∀ X v, T.op (π X v) = π X (T.op v)
  reversal : ∃ r, Reflection χ r ∧ ∀ X, ∃ Y, ∀ v, π X (ρ r v) = ρ r (π Y v)

variable {T : Orientation χ ρ} {U : Orientation ψ σ}
  {S : Submodule ℂ (V ⊗[ℂ] W)}

theorem Full.both (h : Full T π) : BothSigns T.op := by
  let _ := h.simple.1
  obtain ⟨_,R,_⟩ := h.reversal
  exact T.separated R

theorem Full.back (h : Full T π) (h' : Full U δ) (hS : Stable χ ρ π Γ S) :
    transfer T.op U.op (transfer U.op T.op S) = S := by
  obtain ⟨r,R,cov⟩ := h.reversal
  exact le_antisymm (transfer_back_le T.square U.square h'.both S)
    (le_transfer_back U.op (hS.all_even T R h.simple h.scalar cov h.invariant))

theorem Full.change (h : Full T π) (h' : Full U δ) (hS : Stable χ ρ π Γ S) :
    Stable ψ σ δ Γ (transfer U.op T.op S) := by
  obtain ⟨_,R,_⟩ := h.reversal
  exact hS.transfer T R U h'.invariant

theorem Full.zero (h : Full T π) (_h' : Full U δ) :
    transfer U.op T.op (⊥ : Submodule ℂ (V ⊗[ℂ] W)) = ⊥ :=
  bot_unique ((transfer_mono bot_le).trans (transfer_back_le U.square T.square h.both ⊥))

/-- The two lattices of invariant subspaces correspond even if
determinant reversal acts nontrivially on the residual representation.
In particular a chosen irreducible part is still irreducible. -/
theorem Full.grouping (h : Full T π) (h' : Full U δ) (hS : SimplePart χ ρ π Γ S) :
    SimplePart ψ σ δ Γ (transfer U.op T.op S) := by
  have e := h.back h' hS.2.1
  refine ⟨fun hz ↦ hS.1 ?_, h.change h' hS.2.1,?_⟩
  · rw [hz,h'.zero h] at e
    exact e.symm
  intro B hb hB
  have f := h'.back h hB
  rcases hS.2.2 _ ((transfer_mono hb).trans e.le) (h'.change h hB) with h₀|h₁
  · rw [h₀,h.zero h'] at f
    exact .inl f.symm
  rw [h₁] at f
  exact .inr f.symm

#print axioms Full.grouping
end ClassicalFPP.SectionSeven.ParityTensor
