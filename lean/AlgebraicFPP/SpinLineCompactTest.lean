import AlgebraicFPP.SpinLineCoordinates
import AlgebraicFPP.SpinCompactProduct
import AlgebraicFPP.SpinProductDescent

/-! Lemma 7.1 on the compact product of two actual spin groups.
Only the three row identifications, the differential and the character
on the inducing line enter the compact calculation. -/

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

variable {A₀ K A M Z V : Type} [Group K]
  [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  {α : Representation ℂ K A} {μ : Representation ℂ K M}
  {ρ : Representation ℂ K Z}
  {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] End ℂ (standardSpace (Fin (c+d)))}
  {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c))}
  {ε δ : ℂ}
  {I : Finset (Fin c)}

theorem compact_test (C : Restriction α ρ)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (c₀ : RationalRepresentation A₀ V)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hε : ε * ε = 1) (hδ : δ * δ = 1) (Ω : SpinPairMap (c+d) c K)
    (q : IntertwiningMap (α.dual.comp Ω.p) (Ω.large.tprod Ω.small))
    (r : Representation.Equiv (μ.dual.comp Ω.p) ((Ω.first F ε).tprod (Ω.second G δ)))
    (t : Representation.Equiv ((Representation.dual ((pointRepresentation c₀).comp κ)).comp Ω.p)
      ((Ω.first F (-ε)).tprod (Ω.small.tprod (Ω.second G δ))))
    (χ : Signs c →* ℤˣ)
    (he : ∀ s u, C.ev (ρ (Ω.p (Ω.lift (firstAxes c d) s))⁻¹ u) =
      ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f)
    (hz : q C.ζ = ∑ i ∈ I, Pi.basisFun ℂ (Fin (c+d)) (firstAxes c d i) ⊗ₜ[ℂ]
      Pi.basisFun ℂ (Fin c) i) :
    RationalLineTest d I C μ κ (fun ν ↦ ν.Occurs c₀) := by
  obtain ⟨σ,hσ,⟨e⟩⟩ := compact_product_target
    (X := Dual ℂ V) (Y := spinRow F (-ε) ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] spinRow G δ))
    (p := Ω.p) (ρ := Representation.dual ((pointRepresentation c₀).comp κ))
    (π := (Ω.first F (-ε)).tprod (Ω.small.tprod (Ω.second G δ))) t
  let R := pairedProjection (F := F) (G := G) (α := α.dual) (μ := μ.dual)
    (ε := ε) (δ := δ) (σ := σ) Ω q r hσ
  exact rational_line_test (F := F) (G := G) C κ c₀ hd hI hε hδ R
    (Ω.lift (firstAxes c d)) χ
    (Ω.first_signs F ε (firstAxes c d))
    (Ω.second_signs G δ (firstAxes c d))
    he f hi hz e

end Axes
end ClassicalFPP.SectionSeven
