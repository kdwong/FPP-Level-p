import ClassicalFPP.SectionSevenLineTest
import ClassicalFPP.SectionSevenCompactProjection

/-! The detecting types in Lemma 7.1 are constituents of the
rational compact tensor on which the dual contraction takes values. -/

noncomputable section
open Representation Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {I : Finset (Fin c)}
  {A K M Z : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]
  {α : Representation ℂ K A} {ρ : Representation ℂ K Z}
  {C : Restriction α ρ} {μ : Representation ℂ K M}

open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))

theorem LineTest.of_rational (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a) (c₀ : RationalRepresentation A₀ V)
    {W H E X X' Y : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y] [Module ℂ Y]
    {β : Representation ℂ (Signs c) W} (axis : AxisSpin d β)
    (B : SignFibre β (μ.IntertwiningMap ρ))
    (restricts : ∀ m, B.coefficient m = 0 → ∀ f, C.fibre m f = 0)
    {p : H →* K} {σ : Representation ℂ K (X' ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] Y))}
    (D : Contraction p α.dual μ.dual σ E (Fin c → ℂ) X Y)
    (L : LineContraction D I C.ζ)
    (target : σ.Equiv (Representation.dual ((pointRepresentation c₀).comp κ))) :
    LineTest (n := CompactType.dim) d I C μ (typeAt κ) (fun ν ↦ ν.Occurs c₀) :=
  .mk axis B restricts D L (compact_projection κ hsep hc c₀ target)

end ClassicalFPP.SectionSeven
