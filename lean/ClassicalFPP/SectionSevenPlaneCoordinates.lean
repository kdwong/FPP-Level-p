import ClassicalFPP.SectionSevenPlaneTest
import ClassicalFPP.SectionSevenRowPairing

/-! The exceptional projection from simultaneous rotations and
the usual duality of the two compact rows. -/

noncomputable section
open Representation Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven


variable {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {A K M Z : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]
  {α : Representation ℂ K A} {ρ : Representation ℂ K Z}
  {C : Restriction α ρ} {μ : Representation ℂ K M}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ K Y}

/-- The projected weight of the coefficient is a consequence
of the inducing rotation law and the dual coordinates. -/
theorem PlaneTest.of_pairing
    {B G R H E V X W : Type} [Group G] [Group H] [Fintype B]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    (u : V) (U : EvenRow l u) (F : CliffordAlgebra (form B) →ₐ[ℂ] End ℂ X)
    (e : PairedAxes r B) (θ : ℂ) (square : θ * θ = -1)
    (β : Representation ℂ G R) [IsIrreducible β]
    (dim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (T : PlaneRestriction U F e θ β (μ.IntertwiningMap ρ))
    {p : H →* K} (σ : Representation ℂ K (W ⊗[ℂ] X))
    (D : Contraction p α.dual μ.dual σ E (B → ℂ) V X)
    (L : PlaneContraction D F e θ u I j C.ζ)
    (target : σ.Equiv τ.dual)
    (torus : Fin r → End ℂ V)
    (eigen : U.HasTorus torus)
    (initial : Dual ℂ R →ₗ[ℂ] Dual ℂ C.F)
    (basis : V →ₗ[ℂ] X →ₗ[ℂ] M)
    (evaluation : ∀ m f v s, C.fibre m (initial f) (basis v s) = f (T.coefficient m 1 0 v s))
    (hp : RowPairing D.rows.toLinearEquiv basis torus (spinWeightOp F e θ)) :
    PlaneTest l I j C μ τ := by
  refine .mk u U F e θ square β dim T σ D L target torus eigen initial basis evaluation ?_
  intro m f
  exact hp.initial_weight eigen T m f _ (evaluation m f)

end ClassicalFPP.SectionSeven
