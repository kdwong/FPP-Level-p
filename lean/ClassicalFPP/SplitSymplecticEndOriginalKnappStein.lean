import ClassicalFPP.SplitSymplecticEndKnappSteinInput

/-! The original symplectic end scalar deduced from the cited characterization. -/
noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SplitSymplecticEnd
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Jₘ" m => Unit ⊕ Fin m
attribute [local instance] endCompactIndexLinearOrder

private local instance endOriginalSubmoduleAddCommGroup
    {J C H : Type*} [Fintype J] [DecidableEq J] [Group C]
    [AddCommGroup H] [Module ℂ H]
    (ι : C →* Matrix.unitaryGroup J ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- Lemma 4.8 in positive rank, relative to the explicitly cited compact
realization and Knapp--Stein input. The source and target inclusions are
constructed by the proved compact occurrence theorems. The negative target
identification gives the manuscript's factor `(x-(m+1))/(x+(m+1))`. -/
theorem symplectic_end_original_knappStein_transition
    (hEndIntegral : HolomorphicIntertwinerStatement)
    (m : ℕ) (hm : 0 < m) :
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
          ∃ (σ : LieAlgebra.Symplectic.sp {j : Jₘ m // j ≠ Sum.inl ()} ℂ →ₗ⁅ℂ⁆
              Module.End ℂ D.Carrier)
            (T : (endCompactSourceRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
              S.toRepresentation)
            (j : (endCompactTargetRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
              S.toRepresentation)
            (F : EndKnappSteinFamily
              (I := Jₘ m) (C := endCompactIntersectionProduct (Fin m)) (H := D.Carrier)
              (endCompactIntersectionInclusion (J := Fin m)) ρ S (Sum.inl ()) σ T j),
            T ≠ 0 ∧ j ≠ 0 ∧
            (∀ w, (T w).val.val 1 = w (Sum.inl ()) • D.lowest) ∧
            (∀ w, (j w).val.val 1 = w (Sum.inl ()) • D.lowest) ∧
            (∀ x ∈ F.regular,
              -F.scalar x = (x - (m + 1 : ℂ)) / (x + (m + 1 : ℂ))) ∧
            (∀ z : ℂ,
              (fun x : ℂ ↦ (x + (m + 1 : ℂ)) * (-F.scalar x)) =ᶠ[𝓝[≠] z]
                (fun x : ℂ ↦ x - (m + 1 : ℂ))) := by
  obtain ⟨D, d, c, hLie, σ, hSmooth, hKS⟩ :=
    hEndIntegral m hm
  letI := D.addCommGroup
  letI := D.module
  letI := c
  letI := hLie
  let ρ₀ := D.action.comp (endUnitarySymplecticHom m)
  have hcard : Fintype.card (Jₘ m) = m + 1 := by simp [Nat.add_comm]
  let ρ := endCompactFibreRepresentation m ρ₀
  let S := smoothLocallyFinitePart 𝓘(ℝ, Fin d → ℝ)
    (coind endCompactIntersectionInclusion ρ)
  obtain ⟨T, hT, hεT⟩ :
      ∃ T : (endCompactSourceRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
        S.toRepresentation,
        T ≠ 0 ∧ ∀ w, (T w).val.val 1 = w (Sum.inl ()) • D.lowest := by
    rw [hcard]
    exact exists_endSmoothCompactSourceOccurrence
      𝓘(ℝ, Fin d → ℝ) hSmooth m ρ₀ D.lowest D.lowest_ne D.lowest_det
  obtain ⟨j, hj, hεj⟩ :
      ∃ j : (endCompactTargetRepresentation (Fintype.card (Jₘ m))).IntertwiningMap
        S.toRepresentation,
        j ≠ 0 ∧ ∀ w, (j w).val.val 1 = w (Sum.inl ()) • D.lowest := by
    rw [hcard]
    exact exists_endSmoothCompactTargetOccurrence
      𝓘(ℝ, Fin d → ℝ) hSmooth m ρ₀ D.lowest D.lowest_ne D.lowest_det
  obtain ⟨F⟩ := hKS T j hT hj hεT hεj
  have hTe : (endSectionEvaluation _ _ _).comp T.toLinearMap =
      endSourceEvaluation (Sum.inl ()) D.lowest := LinearMap.ext hεT
  have hje : (endSectionEvaluation _ _ _).comp j.toLinearMap =
      endSourceEvaluation (Sum.inl ()) D.lowest := LinearMap.ext hεj
  refine ⟨D, d, c, hLie, σ, T, j, F, hT, hj, hεT, hεj, ?_, ?_⟩
  · intro x hx
    rw [F.scalar_eq D.lowest D.lowest_ne hTe hje x hx]
    simp only [hcard, Nat.cast_add, Nat.cast_one]
    rw [← neg_div, neg_sub]
  · simpa only [hcard, Nat.cast_add, Nat.cast_one] using
      F.meromorphic_transition D.lowest D.lowest_ne hTe hje

end ClassicalFPP.SplitSymplecticEnd
