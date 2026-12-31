import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFibre
import ClassicalFPP.SectionSevenEvaluation

/-! Compact detection from the restrictions to the stabilizer of the planes. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {A K M L Y : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ K A} {μ : Representation ℂ K M} {τ : Representation ℂ K Y}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}

/-- The two compact representations, the raising projection, the compact
Levi actions on the source and the fibre, and the split covector. -/
inductive CompactPlaneRows (l : Fin r → ℕ) (I : Finset (Fin r)) (j : Fin r)
    (α : Representation ℂ K A) (μ : Representation ℂ K M)
    (τ : Representation ℂ K Y) (ζ : Dual ℂ A)
    (c : TauCeti.Comodule ℂ B M) (d : TauCeti.Comodule ℂ B L) : Prop where
  | mk {D G R H E V X W : Type} [Group G] [Group H] [Fintype D]
      [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
      [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup E] [Module ℂ E]
      (u : V) (U : EvenRow l u) (F : CliffordAlgebra (form D) →ₐ[ℂ] End ℂ X)
      (e : PairedAxes r D) (θ : ℂ) (square : θ * θ = -1)
      (β : Representation ℂ G R) [IsIrreducible β]
      (dim : finrank ℂ R * 2 ^ r = finrank ℂ X)
      {p : H →* K} (σ : Representation ℂ K (W ⊗[ℂ] X))
      (C : Contraction p α.dual μ.dual σ E (D → ℂ) V X)
      (P : PlaneContraction C F e θ u I j ζ)
      (target : σ.Equiv τ.dual)
      (torus : Fin r → End ℂ V)
      (eigen : U.HasTorus torus)
      (basis : V →ₗ[ℂ] X →ₗ[ℂ] M)
      (hp : RowPairing C.rows.toLinearEquiv basis torus (spinWeightOp F e θ))
      (T : PlaneFibre l u F e θ β basis torus c d) :
      CompactPlaneRows l I j α μ τ ζ c d

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ K Z}
  {C : Restriction α ρ}

theorem CompactPlaneRows.test
    (R : CompactPlaneRows l I j α μ τ C.ζ c d)
    (q : C.F →ₗ[ℂ] L)
    (p : letI := c; letI := d; μ.IntertwiningMap ρ →ₗ[ℂ] Hom ℂ B M L)
    (hi : Function.Injective p)
    (he : letI := c; letI := d; ∀ m x, p m x = q (C.ev (m x))) :
    PlaneTest l I j C μ τ := by
  let _ := c
  let _ := d
  cases R with
  | mk u U F e θ square β dim σ D P target torus eigen basis hp T =>
    exact PlaneTest.of_pairing u U F e θ square β dim (T.on_copies U eigen hp.spans p hi)
      σ D P target torus eigen ((T.pr 1 0).comp q).dualMap basis (by
        intro m f v s
        change f (T.pr 1 0 (q (C.ev (m (basis v s))))) = f (T.pr 1 0 (p m (basis v s)))
        rw [he]) hp

#print axioms CompactPlaneRows.test
end ClassicalFPP.SectionSeven
