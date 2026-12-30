import AlgebraicFPP.Symplectic.UnitaryExchangeWeights

/-! Linear factors of the projected intertwining identities on a unitary interval. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)


/-- The sum of the exponents for an exchange of two moving pairs and
both the difference and the sum for an exchange with a stationary pair. -/
def ExchangeParameters (a b : Fin d.length) (S : Finset (d.Pairs a))
    (t : Ray) (c s : ℝ) : Prop :=
  ∃ i ∈ S, let x := (d.block a).exponent i + t.val
    (c = (d.block a).content ∧ ∃ j ∈ S, s = x + ((d.block a).exponent j + t.val)) ∨
    ∃ k, a ≤ k ∧ k ≤ b ∧ ∃ j : d.Pairs k, (k = a → j.val ∉ S.image Fin.val) ∧
      c = (d.block k).content ∧
        (s = x - (d.block k).exponent j ∨ s = x + (d.block k).exponent j)

/-- The normalized sphere action has boost coefficients n + 2x − m
and n − 2x − m. For an exchange the constant term is the difference
of the compact Casimir eigenvalues divided by four. -/
def TransitionCoefficients (a b : Fin d.length) (r : Bool) (S : Finset (d.Pairs a))
    (t : Ray) (u v : ℝ) : Prop :=
  (∃ i ∈ S, let x := (d.block a).exponent i + t.val
    u = 2 * (d.sphere a b r + x) ∧ v = 2 * (d.sphere a b r - x)) ∨
  ∃ c s, d.ExchangeParameters a b S t c s ∧
    ∃ j, 0 < j ∧ d.PairWeight a b r j ∧
      u = exchangeIncrement c (d.block a).content j + s ∧
      v = exchangeIncrement c (d.block a).content j - s

variable {d} {a b : Fin d.length} {r : Bool} {S : Finset (d.Pairs a)} {t : Ray}

theorem ExchangeParameters.test {c s : ℝ} (h : d.ExchangeParameters a b S t c s)
    (tests : d.RankOneTests a b r S t) : d.Exchange a r c s := by
  obtain ⟨i,hi,h⟩ := h
  have H := tests i hi
  dsimp only at H h
  rcases h with ⟨rfl,j,hj,rfl⟩ | ⟨k,ak,kb,j,out,rfl,h⟩
  · exact H.2.1 j hj
  rcases h with rfl | rfl
  · exact (H.2.2 k ak kb j out).1
  exact (H.2.2 k ak kb j out).2

theorem TransitionCoefficients.nonzero {u v : ℝ}
    (h : d.TransitionCoefficients a b r S t u v)
    (hd : d.IsValid) (flat : d.Flat a b r) (tests : d.RankOneTests a b r S t) :
    u ≠ 0 ∧ v ≠ 0 := by
  rcases h with ⟨i,hi,h⟩ | ⟨c,s,par,j,hj,pair,rfl,rfl⟩
  · obtain ⟨hu,hv⟩ := h
    rw [hu,hv]
    exact ⟨mul_ne_zero two_ne_zero (tests i hi).1.1, mul_ne_zero two_ne_zero (tests i hi).1.2⟩
  exact exchangeIncrement_regular hd flat pair hj (par.test tests)

end ClassicalFPP.UnitaryBlockDatum
