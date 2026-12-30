import AlgebraicFPP.SpinLineSymmetry
import AlgebraicFPP.SpinScalarSigns
import AlgebraicFPP.CliffordLineProjection
import ClassicalFPP.SectionSevenRationalLine

/-! The compact coefficient and the nonzero Clifford test of Lemma 7.1
from the row action of the ordinary inducing representation. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open Representation SectionSix RationalComodule

open SpinClifford
namespace Axes

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

variable {A₀ K H A M Z V : Type} [Group K] [Group H]
  [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  {α : Representation ℂ K A} {μ : Representation ℂ K M}
  {ρ : Representation ℂ K Z} {p : H →* K}
  {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] End ℂ (standardSpace (Fin (c+d)))}
  {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c))}
  {ε δ : ℂ}
  {σ : Representation ℂ K
    (spinRow F (-ε) ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] spinRow G δ))}
  {I : Finset (Fin c)}

theorem rational_line_test (C : Restriction α ρ)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (c₀ : RationalRepresentation A₀ V)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hε : ε * ε = 1) (hδ : δ * δ = 1)
    (R : SpinRowProjection p α.dual μ.dual F ε σ)
    (g : Signs c → H) (χ : Signs c →* ℤˣ)
    (hl : ∀ s, R.source (g s) = (preserves_spinRow F (firstAxes c d) ε).onRow s)
    (hr : ∀ s, R.fixed (g s) =
      (preserves_spinRow G (Function.Embedding.refl _) δ).onRow s)
    (hf : ∀ s u, C.ev (ρ (p (g s))⁻¹ u) = ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f)
    (hz : R.projection C.ζ = ∑ i ∈ I,
      Pi.basisFun ℂ (Fin (c+d)) (firstAxes c d i) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i)
    (target : σ.Equiv (Representation.dual ((pointRepresentation c₀).comp κ))) :
    RationalLineTest d I C μ κ (fun ν ↦ ν.Occurs c₀) := by
  have hc : 0 < c := by
    obtain ⟨i,_⟩ := hI
    exact Nat.zero_lt_of_lt i.isLt
  have hg (s : Signs c) :
      R.source.tprod R.fixed (g s) =
      (preserves_spinRow F (firstAxes c d) ε).diagonalAction
        (preserves_spinRow G (Function.Embedding.refl _) δ) s := by
    rw [Representation.tprod_apply,hl,hr]
    rfl
  obtain ⟨B,hB⟩ := C.paired_sign_fibre (μ := μ) (p := p)
    (X := spinRow F ε ⊗[ℂ] spinRow G δ) (B := R.source.tprod R.fixed)
    (β := (preserves_spinRow F (firstAxes c d) ε).diagonalAction
      (preserves_spinRow G (Function.Embedding.refl _) δ)) R.rows g χ hg hf f hi
  exact .mk c₀ (W := spinRow F ε ⊗[ℂ] spinRow G δ)
    (line_signs hc hd F G ε δ hε hδ) B hB R.contraction
    (R.paired (firstAxes c d) I C.ζ hz) target

end Axes
end ClassicalFPP.SectionSeven
