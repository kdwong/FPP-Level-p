import ClassicalFPP.SectionSevenRestriction
import ClassicalFPP.SectionSevenExtremal
import ClassicalFPP.SectionSevenPlaneContraction
import ClassicalFPP.SectionSevenMultiplicity

/-! The selected exceptional compact type. We distinguish the
evaluation of a section and the transpose of that evaluation. -/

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

/-- Coordinate identifications in the two spin rows. The transpose
of evaluation on the positive initial string has simultaneous weights
lᵢ. No purity of this tensor or nonvanishing of its projection is
specified. The orientations in the two dual copies are chosen so
that their simultaneous weights are measured in the same order. -/
inductive PlaneTest (l : Fin r → ℕ) (I : Finset (Fin r)) (j : Fin r)
    (C : Restriction α ρ) (μ : Representation ℂ K M) (τ : Representation ℂ K Y) : Prop where
  | mk {B G R H E V X W : Type} [Group G] [Group H] [Fintype B]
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
      (eigen : ∀ w, ∀ v ∈ U.space w, ∀ i, torus i v = (w i : ℂ) • v)
      (initial : Dual ℂ R →ₗ[ℂ] Dual ℂ C.F)
      (basis : V →ₗ[ℂ] X →ₗ[ℂ] M)
      (evaluation : ∀ m f v s, C.fibre m (initial f) (basis v s) = f (T.coefficient m 1 0 v s))
      (weights : ∀ (m : μ.IntertwiningMap ρ) f i, diagonal (torus i) (spinWeightOp F e θ i)
        (D.rows (C.fibre m (initial f))) =
          ((2 * (l i : ℤ) : ℤ) : ℂ) • D.rows (C.fibre m (initial f)))

theorem PlaneTest.detect [FiniteDimensional ℂ A] [FiniteDimensional ℂ M] (T : PlaneTest l I j C μ τ)
    (hl : ∀ i, 2 ≤ l i) (hj : j ∈ I) (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    finrank ℂ (μ.IntertwiningMap ρ) = 1 ∧
      ∃ x : isotypic τ (α.tprod μ),
        C.ev (C.derivativeMap m x) ≠ 0 := by
  cases T with
  | mk u U F e θ square β dim T σ D L target torus eigen initial basis evaluation weights =>
    let : Nontrivial (μ.IntertwiningMap ρ) := ⟨m, 0, hm⟩
    refine ⟨T.multiplicity_one square hl dim, ?_⟩
    obtain ⟨s, _, hne⟩ := T.highest_detects square hl hm
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hne
    have hv : C.fibre m (initial f) ≠ 0 := by
      intro hz
      have he := evaluation m f u s
      rw [hf, hz, LinearMap.zero_apply] at he
      exact zero_ne_one he
    have hn : D.rows (C.fibre m (initial f)) ≠ 0 := fun he ↦
      hv (D.rows.toLinearEquiv.injective (he.trans D.rows.toLinearEquiv.map_zero.symm))
    obtain ⟨x, hx, eq⟩ := U.extremal F e θ square hl torus eigen _ (weights m f)
    have h₀ : x ≠ 0 := fun he ↦ hn (by rw [← eq, he, TensorProduct.tmul_zero])
    apply C.detects m τ D.intertwiner (initial f) target.toIntertwiningMap
    exact fun hz ↦ L.detects square hj h₀ hx eq.symm
      (target.toLinearEquiv.injective (hz.trans target.toLinearEquiv.map_zero.symm))

end ClassicalFPP.SectionSeven
