import ClassicalFPP.SectionFiveExchangeHighestEmbedding
import ClassicalFPP.SectionFiveExchangeZeroCasimir
import ClassicalFPP.SectionFiveDeformation

/-! Casimir scalars on the original irreducible exchange constituents.

Highest-weight uniqueness gives injections into the finite modules already
used for the exchange calculation. Naturality then transfers their proved
Casimir scalars, without an irreducibility assumption on either entire
polynomial module. Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra LieModule MvPolynomial
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)

/-- An injective equivariant map transfers the full Casimir scalar,
by the previously established naturality of the same Casimir. -/
theorem exchangeCompactCasimir_of_injective
    {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
    [AddCommGroup N] [Module ℂ N]
    [LieRingModule exchangeLie N] [LieModule ℂ exchangeLie N]
    (j : M →ₗ⁅ℂ,exchangeLie⁆ N) (hj : Function.Injective j) (c : ℂ)
    (hc : ∀ w : N, exchangeCompactCasimir w = c • w) (v : M) :
    exchangeCompactCasimir v = c • v := by
  apply hj
  rw [exchangeCompactCasimir_natural, hc, map_smul]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
    [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
    [LieModule.IsIrreducible ℂ exchangeLie M]

/-- A highest vector of row `(d,0)` constructs the comparison with the
already defined symmetric power, using highest-weight uniqueness. -/
theorem exchangeHighest_exists_symmetric_injection (d : ℕ) (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = ((d : ℂ) * a + (0 : ℂ) * b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
    ∃ j : M →ₗ⁅ℂ,exchangeLie⁆ S d, Function.Injective j := by
  let w : S d := ⟨(X (Sum.inl (1 : Fin 2)) : Pol) ^ d, isHomogeneous_X_pow _ _⟩
  have hw : w ≠ 0 := by
    intro h
    have hp : ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d) ≠ 0 :=
      pow_ne_zero d (X_ne_zero _)
    exact hp (congrArg Subtype.val h)
  have hwH (a b : ℂ) : ⁅exchangeH a b, w⁆ = ((d : ℂ) * a + (0 : ℂ) * b) • w := by
    apply Subtype.ext
    change SplitSymplecticEnd.definingDerivation (exchangeCartan a b)
      ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d) =
        ((d : ℂ) * a + (0 : ℂ) * b) • ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d)
    simpa only [zero_mul, add_zero] using
      exchange_power_eigen (exchangeCartan a b) (Sum.inl (1 : Fin 2)) a
        (exchangeCartan_vectors a b).2 d
  have hwE (i : Fin 4) : ⁅exchangeE i, w⁆ = 0 := by
    apply Subtype.ext
    change SplitSymplecticEnd.definingDerivation (exchangePositiveRoot i)
      ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d) = 0
    have hb : exchangePositiveRoot i *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1 =
        (0 : ℂ) • Pi.single (Sum.inl (1 : Fin 2)) 1 := by
      simpa only [exchangeB, zero_smul] using (exchangePositiveRoot_vectors i).2
    simpa only [mul_zero, zero_smul] using
      exchange_power_eigen (exchangePositiveRoot i) (Sum.inl (1 : Fin 2)) 0 hb d
  obtain ⟨j, hj, _⟩ := exists_injective_lieHom_of_same_exchange_highest
    (d : ℂ) 0 v w hv hw hH hwH hE₀ hE₁ (hwE 0) (hwE 1)
  exact ⟨j, hj⟩

/-- The symmetric-row Casimir formula holds on every vector of the
original irreducible constituent, including row `(0,0)`. -/
theorem exchangeCompactCasimir_symmetric_highest (d : ℕ) (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = ((d : ℂ) * a + (0 : ℂ) * b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) (u : M) :
    exchangeCompactCasimir u = ((d : ℂ) * (d + 4) / 2) • u := by
  obtain ⟨j, hj⟩ := exchangeHighest_exists_symmetric_injection d v hv hH hE₀ hE₁
  exact exchangeCompactCasimir_of_injective j hj _ (exchangeCompactCasimir_degree d) u

set_option maxHeartbeats 250000 in
/-- A highest vector of row `(n+1,1)` constructs the comparison with
the actual homogeneous hook by the same highest-weight theorem. -/
theorem exchangeHighest_exists_hook_injection (n : ℕ) (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = (((n : ℂ) + 1) * a + b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
    ∃ j : M →ₗ⁅ℂ,exchangeLie⁆ exchangeDegreeHook (Fin 2) (n + 1),
      Function.Injective j := by
  let w : exchangeDegreeHook (Fin 2) (n + 1) :=
    ⟨exchangeVectorFinite n, exchangeVectorFinite_mem n⟩
  let ι : exchangeDegreeHook (Fin 2) (n + 1) →ₗ⁅ℂ,exchangeLie⁆
      (Pol ⊗[ℂ] (ExchangeIndex → ℂ)) :=
    ((exchangeDegreeTensorInclusion (n + 1)).restrictLie exchangeLie).comp
      (exchangeDegreeHook (Fin 2) (n + 1)).incl
  have hι : Function.Injective ι := by
    intro x y h
    apply Subtype.ext
    apply exchangeDegreeTensorInclusion_injective (n + 1)
    exact h
  have hιw : ι w = exchangeVector n := exchangeVectorFinite_inclusion n
  have hw : w ≠ 0 := by
    intro h
    apply exchangeVector_ne_zero n
    rw [← hιw, h, map_zero]
  have hwH (a b : ℂ) : ⁅exchangeH a b, w⁆ = (((n : ℂ) + 1) * a + (1 : ℂ) * b) • w := by
    apply hι
    rw [ι.map_lie, hιw, map_smul, hιw]
    change ⁅exchangeCartan a b, exchangeVector n⁆ = _
    rw [show ((n : ℂ) + 1) * a + (1 : ℂ) * b = (n : ℂ) * a + b + a by ring]
    exact exchangeVector_cartan n a b
  have hwE (i : Fin 4) : ⁅exchangeE i, w⁆ = 0 := by
    apply hι
    rw [ι.map_lie, hιw, map_zero]
    exact exchangeVector_positive n i
  obtain ⟨j, hj, _⟩ := exists_injective_lieHom_of_same_exchange_highest
    ((n : ℂ) + 1) 1 v w hv hw (by simpa only [one_mul] using hH) hwH
    hE₀ hE₁ (hwE 0) (hwE 1)
  exact ⟨j, hj⟩

/-- The hook-row Casimir formula holds on every vector of the original
irreducible constituent; all positive hook degrees are included. -/
theorem exchangeCompactCasimir_hook_highest (n : ℕ) (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = (((n : ℂ) + 1) * a + b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) (u : M) :
    exchangeCompactCasimir u =
      ((((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) + 4) + 3) / 2) • u := by
  obtain ⟨j, hj⟩ := exchangeHighest_exists_hook_injection n v hv hH hE₀ hE₁
  exact exchangeCompactCasimir_of_injective j hj _
    (exchangeCompactCasimir_degreeHook (n + 1)) u

/-- For a dominant highest row whose second entry is at most one, the
Casimir scalar on every vector is the manuscript's displayed quadratic
expression. The two previously proved highest-weight comparisons suffice. -/
theorem exchangeCompactCasimir_small_highest (μ : Weight 2)
    (hdom : μ 1 ≤ μ 0) (hsmall : μ 1 ≤ 1)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ =
      ((μ 0 : ℂ) * a + (μ 1 : ℂ) * b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) (u : M) :
    exchangeCompactCasimir u =
      (exchangeCasimir (μ 0 : ℝ) (μ 1 : ℝ) : ℂ) • u := by
  rcases (show μ 1 = 0 ∨ μ 1 = 1 by omega) with hb | hb
  · have hvH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ =
        ((μ 0 : ℂ) * a + (0 : ℂ) * b) • v := by
      simpa only [hb, Nat.cast_zero] using hH
    simpa [exchangeCasimir, hb] using
      exchangeCompactCasimir_symmetric_highest (μ 0) v hv hvH hE₀ hE₁ u
  · have hpos : 0 < μ 0 := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hvH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = (((n : ℂ) + 1) * a + b) • v := by
      simpa [hn, hb] using hH
    convert exchangeCompactCasimir_hook_highest n v hv hvH hE₀ hE₁ u using 1 <;>
      simp [exchangeCasimir, hn, hb] <;> ring

end ClassicalFPP.SectionFive
