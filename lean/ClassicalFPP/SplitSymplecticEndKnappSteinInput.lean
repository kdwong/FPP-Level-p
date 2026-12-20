import ClassicalFPP.SplitSymplecticEndKnappStein
import ClassicalFPP.SplitSymplecticEndHolomorphicSeries

/-!
The symplectic end transition with the published compact realization.

The external input below combines the holomorphic discrete series of
Asgari--Schmidt, Section 3.5, with Knapp--Stein, *Intertwining Operators for
Semisimple Groups, II*, Section 1 (compact realization), Theorem 6.6,
Proposition 7.1, Lemma 8.3, and Proposition 8.5(v). The induced differential
is specified by its parabolic evaluation, compact differential, and compact
covariance. These are part of the cited specialization, not additional
theorems proved in this file. No target coefficient is included in that
input. The coefficient is deduced by `EndKnappSteinFamily.scalar_eq`.
-/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Jₘ" m => Unit ⊕ Fin m
local notation "i₀" => (Sum.inl () : Unit ⊕ Fin _)

/-- An order on the indices used for the matrix symplectic algebra. -/
abbrev endCompactIndexLinearOrder (m : ℕ) : LinearOrder (Jₘ m) :=
  Sum.Lex.linearOrder

attribute [local instance] endCompactIndexLinearOrder

private local instance endInputSubmoduleAddCommGroup
    {J C H : Type*} [Fintype J] [DecidableEq J] [Group C]
    [AddCommGroup H] [Module ℂ H]
    (ι : C →* Matrix.unitaryGroup J ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- Published compact-realization and normalized Knapp--Stein
characterization for the holomorphic symplectic inducing representation.
The original group representation, the smooth compact realization, and
the differentiated action occur in one existence assertion. The target
scalar remains unspecified. -/
axiom exists_endHolomorphicKnappStein_realization (m : ℕ) (hm : 0 < m) :
    ∃ D : EndHolomorphicDiscreteSeries m,
      letI := D.addCommGroup
      letI := D.module
      ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup (Jₘ m) ℂ),
        letI := c
        ∃ hLie : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup (Jₘ m) ℂ),
          letI := hLie
          let ρ := endCompactFibreRepresentation m
            (D.action.comp (endUnitarySymplecticHom m))
          let S := smoothLocallyFinitePart 𝓘(ℝ, Fin d → ℝ)
            (coind endCompactIntersectionInclusion ρ)
          ∃ σ : LieAlgebra.Symplectic.sp {j : Jₘ m // j ≠ Sum.inl ()} ℂ →ₗ⁅ℂ⁆
              Module.End ℂ D.Carrier,
            ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix (Jₘ m) (Jₘ m) ℂ) ∞
              (fun g : Matrix.unitaryGroup (Jₘ m) ℂ ↦ g.val) ∧
            ∀ (T : (endCompactSourceRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
                S.toRepresentation)
              (j : (endCompactTargetRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
                S.toRepresentation),
              T ≠ 0 → j ≠ 0 →
              (∀ w, (T w).val.val 1 = w (Sum.inl ()) • D.lowest) →
              (∀ w, (j w).val.val 1 = w (Sum.inl ()) • D.lowest) →
              Nonempty (EndKnappSteinFamily
                (I := Jₘ m) (C := endCompactIntersectionProduct (Fin m)) (H := D.Carrier)
                (endCompactIntersectionInclusion (J := Fin m)) ρ S
                (Sum.inl ()) σ T j)

end ClassicalFPP.SplitSymplecticEnd
