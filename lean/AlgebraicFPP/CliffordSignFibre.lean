import ClassicalFPP.SectionSevenSignRestriction
import AlgebraicFPP.CliffordSignConjugation

/-! The simultaneous signs on tensor products of two spinor spaces.
The individual lifts need only preserve the specified summands. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

namespace Axes

def Preserves (C : Axes c X) (U : Submodule ℂ X) : Prop :=
  ∀ s : Signs c, ∀ x ∈ U, C.lift s x ∈ U

variable {C : Axes c X} {D : Axes c Y}
    {U : Submodule ℂ X} {V : Submodule ℂ Y}
    (h : C.Preserves U) (k : D.Preserves V)

def Preserves.onRow (h : C.Preserves U) (s : Signs c) : End ℂ U :=
  (C.lift s).restrict (h s)

theorem Preserves.onRow_apply (s : Signs c) (x : U) :
    (h.onRow s x).val = C.lift s x.val := rfl

def Preserves.factor (h : C.Preserves U) : SignFactor C U where
  inclusion := U.subtype
  injective := U.subtype_injective
  action := h.onRow
  equivariant := h.onRow_apply

abbrev Preserves.diagonalAction (h : C.Preserves U) (k : D.Preserves V) :=
  h.factor.representation k.factor

theorem Preserves.diagonal_pure (s : Signs c) (u : U) (v : V) :
    h.diagonalAction k s (u ⊗ₜ[ℂ] v) = h.onRow s u ⊗ₜ[ℂ] k.onRow s v :=
  h.factor.pure k.factor s u v

end Axes
end ClassicalFPP.SectionSeven
