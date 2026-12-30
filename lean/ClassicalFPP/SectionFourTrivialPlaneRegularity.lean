import ClassicalFPP.SectionFourTrivialLocal
import ClassicalFPP.SectionFourPlaneKnappSteinTransition

/-! The plane transition on the nonnegative ray of Proposition 4.10. -/

noncomputable section

open scoped Topology

namespace ClassicalFPP.SectionFour

/-- The normalized plane-and-line scalar of Lemma 4.9 has a regular
representative with nonzero value at both exchange parameters throughout
the nonnegative moving ray. The meromorphic scalar is the one supplied
by the Knapp–Stein input for the plane. -/
theorem planeExchange_regular_on_trivialLine_ray
    (hPlaneIntegral : RealPlane.NormalizedPlaneIntertwinerStatement)
    (p k : ℕ) (hk : 2 ≤ k)
    {ℓ h x t : ℝ} (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x)
    (ht : |t| + ((k : ℝ) - 1) / 2 ≤ ℓ) :
    ∃ a : ℂ → ℂ, MeromorphicOn a Set.univ ∧
      ∀ v : ℝ, 0 ≤ v → ∀ s : ℝ, (s = t ∨ s = -t) →
        ∃ b : ℂ → ℂ, AnalyticAt ℂ b ((x + v + s : ℝ) : ℂ) ∧
          b ((x + v + s : ℝ) : ℂ) ≠ 0 ∧ a =ᶠ[𝓝[≠] ((x + v + s : ℝ) : ℂ)] b := by
  obtain ⟨a, ha, htransition⟩ := RealPlane.planeKnappStein_Vk_meromorphic_scalar (hPlaneIntegral := hPlaneIntegral) p k hk
  refine ⟨a, ha, ?_⟩
  intro v hv s hs
  obtain ⟨_, hminus, hplus, _, _, _⟩ := moving_trivial_line_bounds (m := 0) (y := 0)
    hℓ hgap hx hv (by simpa using hℓ) ht (by simpa using hℓ)
  have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
  have hbound : ((k : ℝ) + 1) / 2 < x + v + s := by
    rcases hs with rfl | rfl
    · exact hplus
    · simpa only [sub_eq_add_neg] using hminus
  apply transition_germ_regular_nonzero hpos hbound
  simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat] using htransition ((x + v + s : ℝ) : ℂ)

end ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

/-- A compact type with a nonzero evaluation into the discrete plane
coefficient has degree at least the lowest absolute plane weight. -/
theorem planeDiscreteEvaluation_degree_le {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule compactLie W] [LieModule ℂ compactLie W]
    [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]
    (k l : ℕ) (v : W) (hv : compact_sl2.HasPrimitiveVectorWith v (2 * (l : ℂ)))
    (φ : W →ₗ[ℂ] planeDiscreteCarrier) (hne : φ ≠ 0)
    (hφ : ∀ w : W, φ ⁅cartanH, w⁆ = (2 : ℂ) • planeDiscreteH k (φ w)) : k ≤ l := by
  by_contra! hlt
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  have hφ' : IsPlaneCartanEvaluation φ := by
    intro w
    change φ ⁅cartanH, w⁆ = (2 : ℂ) • (planeDiscreteLieAction k planeH) (φ w)
    exact (hφ w).trans (by rw [planeDiscreteLieAction_H])
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (l : ℂ)) v hv
  apply hne
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro w ⟨j, rfl⟩
  change φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ j) v) = 0
  by_cases hj : j ≤ 2 * l
  · have ha : -(k : ℤ) < (l : ℤ) - j := by omega
    have hb : (l : ℤ) - j < (k : ℤ) := by omega
    have he := planeEvaluation_lowering_eigenvector φ hφ' (l : ℂ) v hv j
    change (planeDiscreteLieAction k planeH) (φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ j) v)) =
      ((l : ℂ) - (j : ℂ)) • φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ j) v) at he
    rw [planeDiscreteLieAction_H] at he
    apply planeDiscrete_no_middle_weight k ((l : ℤ) - j) ha hb
    simpa only [Int.cast_sub, Int.cast_natCast] using he
  · have hprimitive : compact_sl2.HasPrimitiveVectorWith v ((2 * l : ℕ) : ℂ) := by simpa using hv
    rw [highest_string_zero_of_gt (2 * l) v hprimitive j (Nat.lt_of_not_ge hj), map_zero]

end ClassicalFPP.SectionFour.RealPlane
