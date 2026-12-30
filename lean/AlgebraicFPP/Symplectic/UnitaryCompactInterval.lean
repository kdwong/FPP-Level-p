import AlgebraicFPP.Symplectic.UnitaryRankOneProduct

/-! Evaluation of the moving character in the unitary compact picture. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)


local notation "V[" n "]" => Fin n → ℂ
local notation "M[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- The two affine families of projected Lie actions on a compact interval.
The first variation is taken before projecting the tensor. The formula
at the identity is the usual normalized compact picture formula, where
the term independent of t includes the half density. Factorization is
on the compact space before passage to the irreducible image. -/
structure IntervalPicture (a b : Fin d.length) (r : Bool) (S : Finset (d.Pairs a))
    (i : d.Pairs a) (Q : LocalForm) extends CompactRay Q where
  m : ℕ
  weight : Fin m → (k : Fin d.length) → d.Pairs k → ℝ
  value : Module.Dual ℂ (V[m])
  nonzero : value ≠ 0
  equivariant : ∀ v : Fin m, ∀ k, a ≤ k → k ≤ b → ∀ j,
    ((d.entry r a + weight v k j : ℝ) : ℂ) * value (Pi.basisFun ℂ (Fin m) v) =
      ((2 * (d.block k).content : ℝ) : ℂ) * value (Pi.basisFun ℂ (Fin m) v)
  D : ℕ
  tensor : Matrix (d.Pairs a) (d.Pairs a) ℂ → (V[m]) →ₗ[ℂ] (V[D])
  project : Module.End ℂ (V[D])
  highest : ∀ v, (∀ k, a ≤ k → k ≤ b → ∀ j, weight v k j = d.entry (!r) k) →
    project (tensor (Matrix.single i i 1) (Pi.basisFun ℂ (Fin m) v)) =
      tensor (Matrix.single i i 1) (Pi.basisFun ℂ (Fin m) v)
  pos : Ray → (V[D]) →ₗ[ℂ] (V[n])
  neg : Ray → (V[D]) →ₗ[ℂ] (V[n])
  N : ℕ
  includeType : (V[n]) →ₗ[ℂ] (V[N])
  variation : (V[D]) →ₗ[ℂ] (V[N])
  projected : (V[D]) →ₗ[ℂ] (V[n])
  natural : ∀ z, includeType (projected z) = variation (project z)
  intertwines : ∀ t z, A t *ᵥ pos t z = neg t z
  forward : ∀ t z, pos t z = pos origin z + (t.val : ℂ) • projected z
  opposite : ∀ t z, neg t z = neg origin z - (t.val : ℂ) • projected z
  atOne : Module.Dual ℂ (V[N])
  compactEvaluation : ∀ Y v,
    atOne (variation (tensor Y v)) = (∑ j ∈ S, Y j j) * value v
  product : ∀ t, ∃ L : List M[n], complementary t = L.prod ∧
    ∀ T ∈ L, d.ProjectedFactor a b r S t T

variable {d} {a b : Fin d.length} {r : Bool} {S : Finset (d.Pairs a)}
  {i : d.Pairs a} {Q : LocalForm}

/-- The angular condition and the complementary determinant follow from
compact equivariance and the individual rank-one projected actions. -/
def IntervalPicture.terminal (R : d.IntervalPicture a b r S i Q)
    (hd : d.IsValid) (flat : d.Flat a b r) : d.TerminalActions a b r S i Q where
  toCompactRay := R.toCompactRay
  m := R.m
  weight := R.weight
  φ v := R.value (Pi.basisFun ℂ (Fin R.m) v)
  frobenius := by
    intro h
    apply R.nonzero
    apply (Pi.basisFun ℂ (Fin R.m)).ext
    intro v
    exact congrFun h v
  angular v hv k ak kb j :=
    Complex.ofReal_injective (mul_right_cancel₀ hv (R.equivariant v k ak kb j))
  D := R.D
  tensor Y v := R.tensor Y (Pi.basisFun ℂ (Fin R.m) v)
  project := R.project
  cartan := R.highest
  source := R.pos origin
  target := R.neg origin
  slope := R.projected
  intertwine t z := by
    have h := R.intertwines t z
    rw [R.forward t z, R.opposite t z] at h
    exact h
  evaluation := R.atOne.comp R.includeType
  coefficient := R.atOne.comp R.variation
  natural z := congrArg R.atOne (R.natural z)
  differential Y v := by
    rw [LinearMap.comp_apply, R.compactEvaluation]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  factors t tests := complementary_det_ne_zero hd flat tests (R.product t)

end ClassicalFPP.UnitaryBlockDatum
