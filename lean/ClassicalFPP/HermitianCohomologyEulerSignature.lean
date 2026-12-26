import ClassicalFPP.HermitianHomologySignature
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

noncomputable section

open CategoryTheory

namespace ClassicalFPP

/-- The consecutive fragment with middle term in degree `n + 1`. -/
abbrev cochainShortComplexAtSuccessor (C : CochainComplex (ModuleCat ℂ) ℕ) (n : ℕ) :
    ShortComplex (ModuleCat ℂ) :=
  ShortComplex.mk (C.d n (n + 1)) (C.d (n + 1) (n + 2)) (C.d_comp_d _ _ _)

private abbrev incomingRank (C : CochainComplex (ModuleCat ℂ) ℕ) (i : ℕ) :=
  Module.finrank ℝ (LinearMap.range (C.d (i - 1) i).hom)

private theorem incomingRank_eq_euler
    (C : CochainComplex (ModuleCat ℂ) ℕ) [∀ i, FiniteDimensional ℂ (C.X i)] (m : ℕ)
    (hexact : ∀ i < m, LinearMap.range (C.d (i - 1) i).hom = LinearMap.ker (C.d i (i + 1)).hom) :
    (-1 : ℤ) ^ m * (∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * Module.finrank ℝ (C.X i)) =
      -(incomingRank C m : ℤ) := by
  have hzero : incomingRank C 0 = 0 := by
    have hz : C.d 0 0 = 0 := C.shape _ _ (by simp [ComplexShape.up])
    change Module.finrank ℝ (LinearMap.range (C.d 0 0).hom) = 0
    have hz' : (C.d 0 0).hom = 0 := congrArg ModuleCat.Hom.hom hz
    rw [finrank_real_of_complex, hz', LinearMap.range_zero, finrank_bot, mul_zero]
  have hstep (i : ℕ) (hi : i < m) :
      (Module.finrank ℝ (C.X i) : ℤ) = incomingRank C i + incomingRank C (i + 1) := by
    have h := (C.d i (i + 1)).hom.finrank_range_add_finrank_ker
    rw [← hexact i hi] at h
    have h' : Module.finrank ℝ (C.X i) = incomingRank C i + incomingRank C (i + 1) := by
      simp only [finrank_real_of_complex]
      change 2 * Module.finrank ℂ (C.X i) =
        2 * Module.finrank ℂ (LinearMap.range (C.d (i - 1) i).hom) +
          2 * Module.finrank ℂ (LinearMap.range (C.d i (i + 1)).hom)
      omega
    exact_mod_cast h'
  suffices h : ∀ d : ℕ, d ≤ m →
      (-1 : ℤ) ^ d * (∑ i ∈ Finset.range d, (-1 : ℤ) ^ i * Module.finrank ℝ (C.X i)) =
        -(incomingRank C d : ℤ) from h m le_rfl
  intro d hd
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, hzero, Nat.cast_zero, neg_zero]
  | succ d ih =>
    have hpow : (-1 : ℤ) ^ d * (-1 : ℤ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    let D := ∑ i ∈ Finset.range d, (-1 : ℤ) ^ i * Module.finrank ℝ (C.X i)
    calc
      _ = -((-1 : ℤ) ^ d * D) -
          ((-1 : ℤ) ^ d * (-1 : ℤ) ^ d) * Module.finrank ℝ (C.X d) := by
        rw [Finset.sum_range_succ, pow_succ]
        change ((-1 : ℤ) ^ d * (-1)) * (D + (-1 : ℤ) ^ d * Module.finrank ℝ (C.X d)) = _
        ring
      _ = _ := by
        rw [show (-1 : ℤ) ^ d * D = -(incomingRank C d : ℤ) from ih (by omega),
          hpow, one_mul, hstep d (by omega)]
        ring

/-- If a finite-dimensional cochain complex is exact in degrees
$0,\ldots,n$, the negative index in degree $n+1$ equals the negative
index of the cochain form plus the signed Euler characteristic of the
preceding cochain spaces. Indices and dimensions are taken over $\mathbb R$. -/
theorem cohomologyHermitianForm_negativeIndex_eq_euler
    (C : CochainComplex (ModuleCat ℂ) ℕ) [∀ i, FiniteDimensional ℂ (C.X i)] (n : ℕ)
    (hexact : ∀ i < n + 1, C.ExactAt i)
    (b : (C.X (n + 1)) →ₗ⋆[ℂ] (C.X (n + 1)) →ₗ[ℂ] ℂ) (hb : b.IsSymm) (hsep : b.SeparatingLeft)
    (e : (C.X n) →ₗ⋆[ℂ] (C.X (n + 2)) →ₗ[ℂ] ℂ) (hperf : Function.Surjective e)
    (h : ∀ x z, b ((C.d n (n + 1)) x) z = e x ((C.d (n + 1) (n + 2)) z)) :
    let S := cochainShortComplexAtSuccessor C n
    let H := homologyHermitianForm S b hb e h
    (sigNeg (hermitianRealPart H).toQuadraticMap : ℤ) =
      sigNeg (hermitianRealPart b).toQuadraticMap +
        (-1 : ℤ) ^ (n + 1) *
          (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank ℝ (C.X i)) := by
  let S := cochainShortComplexAtSuccessor C n
  let Z := LinearMap.ker S.g.hom
  let B := LinearMap.range S.moduleCatToCycles
  have hbmap : B.map Z.subtype = LinearMap.range S.f.hom := by
    rw [← LinearMap.range_comp]
    rfl
  have hdim : Module.finrank ℝ B = incomingRank C (n + 1) := by
    have hmap : Module.finrank ℂ B = Module.finrank ℂ (B.map Z.subtype) :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Z.subtype Z.injective_subtype B)
    simp only [incomingRank, finrank_real_of_complex]
    rw [hmap, hbmap]
    rfl
  have hi := (homologyHermitianForm_inertia S b hb hsep e hperf h).2
  change sigNeg (hermitianRealPart b).toQuadraticMap =
    sigNeg (hermitianRealPart (homologyHermitianForm S b hb e h)).toQuadraticMap +
      Module.finrank ℝ B at hi
  change (sigNeg (hermitianRealPart (homologyHermitianForm S b hb e h)).toQuadraticMap : ℤ) =
    sigNeg (hermitianRealPart b).toQuadraticMap +
      (-1 : ℤ) ^ (n + 1) *
        (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank ℝ (C.X i))
  have he (i : ℕ) (hi : i < n + 1) :
      LinearMap.range (C.d (i - 1) i).hom = LinearMap.ker (C.d i (i + 1)).hom := by
    have hp : (ComplexShape.up ℕ).prev i = i - 1 := by
      cases i with
      | zero => exact CochainComplex.prev_nat_zero
      | succ j => exact CochainComplex.prev_nat_succ j
    exact ((C.exactAt_iff' (i := i - 1) (j := i) (k := i + 1)
      hp (CochainComplex.next ℕ i)).mp (hexact i hi)).moduleCat_range_eq_ker
  rw [incomingRank_eq_euler C (n + 1) he, ← hdim]
  omega

end ClassicalFPP
