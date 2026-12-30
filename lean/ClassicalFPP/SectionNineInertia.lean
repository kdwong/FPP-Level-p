import ClassicalFPP.SectionNineOperators

/-! Lemma 9.1. Constancy of the radical and a negative vector at the original parameter. -/

noncomputable section
open Filter
open scoped Topology
namespace ClassicalFPP.SectionNine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A negative line at one parameter gives a negative line at any other
parameter of a continuous family of constant nullity. -/
theorem negative_of_constant_nullity {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (Q : T → QuadraticForm ℝ V) (hc : Continuous fun p : T × V ↦ Q p.1 p.2)
    (r : ℕ) (hr : ∀ t, Module.finrank ℝ (Q t).radical = r) (s t : T)
    (z : V) (hz : Q s z < 0) : ∃ v, Q t v < 0 := by
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hline : ((-Q s).restrict (Submodule.span ℝ {z})).PosDef := by
    intro v hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
    have ha₀ : a ≠ 0 := fun h ↦ hv (Subtype.ext (by simpa [h] using ha.symm))
    change 0 < -(Q s v.val)
    rw [← ha, QuadraticMap.map_smul, smul_eq_mul, ← mul_neg]
    exact mul_pos (mul_self_pos.mpr ha₀) (neg_pos.mpr hz)
  have hi := le_sigNeg_of_negDef (Q := Q s) hline
  rw [finrank_span_singleton (K := ℝ) hne, (inertia_eq_of_preconnected Q hc r hr s t).2] at hi
  obtain ⟨N, hN, hn⟩ := exists_finrank_eq_sigNeg_and_negDef (Q t)
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (hN.symm ▸ hi : 0 < Module.finrank ℝ N)
  exact ⟨v.val, neg_pos.mp (hn v hv)⟩

/-- The fixed internal factors may be singular. The complementary factors
leave their kernel unchanged. The limiting Weyl element sends the chosen
nonzero traceless diagonal vector to its negative. -/
theorem spherical_negative (g : LinearMap.BilinForm ℝ V)
    (hc : Continuous fun p : V × V ↦ g p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (B : Module.End ℝ V) (es : List (Exchange V))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v w, g (exchanges es t (B v)) w = g (exchanges es t (B w)) v)
    (z : V) (hne : z ≠ 0) (hB : B z = z) (hw : reflections es z = -z) :
    ∃ v, g (exchanges es 0 (B v)) v < 0 := by
  have ht : Tendsto (fun t ↦ g (exchanges es t (B z)) z) atTop (𝓝 (-g z z)) := by
    have he := ((g.flip z).continuous_of_finiteDimensional.tendsto _).comp
      (exchanges_limit es z)
    rw [hB]
    simpa only [hw, Function.comp_def, map_neg] using! he
  obtain ⟨t, ht₀, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (neg_neg_of_pos (hp z hne)))).exists
  let T := Set.Ici (0 : ℝ)
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let A : T → Module.End ℝ V := fun s ↦ (exchanges es s.val).comp B
  let Q : T → QuadraticForm ℝ V := fun s ↦ (show LinearMap.BilinForm ℝ V from LinearMap.comp g (A s)).toQuadraticMap
  have hq : Continuous fun p : T × V ↦ Q p.1 p.2 := by
    have hm := exchanges_continuous es (fun p : T × V ↦ p.1.val)
      (continuous_subtype_val.comp continuous_fst) (fun p ↦ p.1.property)
      (fun p ↦ B p.2) (B.continuous_of_finiteDimensional.comp continuous_snd)
    exact hc.comp (hm.prodMk continuous_snd)
  have hr (s : T) : (Q s).radical = LinearMap.ker B := by
    have he : ∀ v w, (LinearMap.comp g (A s)) v w = (LinearMap.comp g (A s)) w v := hs _ s.property
    unfold Q
    rw [QuadraticMap.radical_eq_ker_associated, QuadraticMap.associated_left_inverse ℝ he]
    ext v
    change g (exchanges es s.val (B v)) = 0 ↔ B v = 0
    constructor
    · intro h
      by_contra hn
      have h₀ := (map_ne_zero_iff _ (exchanges_injective es s.property)).mpr hn
      have h₁ := hp _ h₀
      rw [h, LinearMap.zero_apply] at h₁
      exact lt_irrefl _ h₁
    · intro h
      rw [h, map_zero, map_zero]
  exact negative_of_constant_nullity Q hq (Module.finrank ℝ (LinearMap.ker B))
    (fun s ↦ by rw [hr]) ⟨t, ht₀⟩ ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ z ht

end ClassicalFPP.SectionNine
