import AlgebraicFPP.UnitaryChainSigns
import ClassicalFPP.SectionSevenChains
import ClassicalFPP.SectionSevenNeighbors
import ClassicalFPP.SectionThreeUnitary

/-! Reflection of a crossing chain, with the prescribed direction at
the smaller-content boundary of the contragredient. -/

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSeven

variable {p q a b : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}

section
open private ClassicalFPP.UnitaryBlockDatum.dual_mem from ClassicalFPP.SectionThreeUnitaryGaps

/-- The endpoints of the gap need not be attained within this chain. -/
theorem reflected_gap (hc : d.IsFundamental) {l r : ℝ} (gap : d.AvoidsGap l r)
    (high : ∀ k, r ≤ (d.block k).content) :
    d.dual.IsFundamental ∧ d.dual.AvoidsGap (-r) (-l) ∧
      ∀ k, (d.dual.block k).content ≤ -r := by
  refine ⟨⟨hc.1, ?_⟩, ⟨by linarith [gap.1], ?_⟩, ?_⟩
  · intro i j hij
    rw [d.dual_content j, d.dual_content i, neg_sub_neg]
    exact hc.2 j.rev i.rev (by simp only [Fin.val_rev]; omega)
  · intro x hx
    rcases gap.2 _ ((ClassicalFPP.UnitaryBlockDatum.dual_mem d x).mp hx) with h | h
    · exact Or.inr (by linarith)
    exact Or.inl (by linarith)
  intro k
  rw [d.dual_content k]
  exact neg_le_neg (high _)

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}

/-- The prescribed boundary theorem on the contragredient gives an
actual witness on the original unitary module. Its lowered row is
constant from the crossing block to the endpoint of the interval. -/
theorem reflected_crossing (L : F.ChainSigns) (hd : d.IsValid)
    (hc : d.IsFundamental) (norm : F.Normalized d H)
    {l r : ℝ} (gap : d.AvoidsGap l r) (high : ∀ k, r ≤ (d.block k).content)
    {k : Fin d.dual.length} (hit : d.dual.Reaches k (-l))
    {u : Bool} (lower : d.dual.LowerAt k (direction u)) :
    ∃ (b : Fin d.dual.length) (i : Fin p) (j : Fin q),
      k ≤ b ∧ d.dual.Flat k b u ∧
      (if u then d.dual.topBlock i else d.dual.bottomBlock j) = b ∧
      F.DirectionalWitness d H (opposite (direction u)) i.rev j.rev := by
  obtain ⟨H', hn, dual⟩ := L.duality d hd H norm
  obtain ⟨chain, gap', low⟩ := reflected_gap hc gap high
  have valid := d.dual_valid hd
  obtain ⟨a, b, ka, ab, hit', flat, free, stop⟩ := d.dual.exterior_interval valid hit
    (d.dual.strictBelow_of_lower valid u lower)
  obtain ⟨i, j, dir, strict, neg⟩ := L.crossing valid chain hn gap' low ab hit'
    (d.dual.flat_tail ka flat) free stop
  refine ⟨b, i, j, ka.trans ab, flat, ?_, ?_, ?_⟩
  · cases u
    · exact dir.2
    exact dir.1
  · let μ := d.lowestWeight.shift (opposite (direction u)) i.rev j.rev
    have hn' : F.NegativeOn d.dual H' (contragredient μ) := by
      unfold μ
      rw [dual_shift, ← d.dual_lowest, opposite_opposite, Fin.rev_rev, Fin.rev_rev]
      exact neg.1
    obtain ⟨hτ, v, hv, lt⟩ := hn'
    obtain ⟨hμ, w, hw, eq⟩ := dual μ hτ v hv
    exact ⟨hμ, w, hw, eq.trans_lt lt⟩
  exact L.pieri _ hd.2.2.2.2.2.2 _ _ _ (d.strict_of_dual strict)

end

namespace Position
variable {ε δ : ℕ} (C : Position α β ε δ d s)

/-- A strict inequality between the original compact entries gives
a strict inequality on the same row of the chain. -/
theorem bottom_strict {i j : Fin q} (hij : i < j)
    (lt : β (C.bottom j) < β (C.bottom i)) :
    d.lowestWeight.bottom j < d.lowestWeight.bottom i := by
  have hi := C.bottom_site i
  have hj := C.bottom_site j
  unfold SectionFour.unitaryBottomSite at hi hj
  have diff : (C.bottom i).val + j.val ≤ (C.bottom j).val + i.val := by
    have h := C.bottom.strictMono
    exact (show (C.bottom i).val + j.val ≤ (C.bottom j).val + i.val from by
      have step : ∀ t : ℕ, ∀ k : Fin q, i.val + t = k.val →
          (C.bottom i).val + t ≤ (C.bottom k).val := by
        intro t
        induction t with
        | zero =>
          intro k hk
          have : i = k := Fin.ext (by omega)
          subst k
          omega
        | succ t ih =>
          intro k hk
          let r : Fin q := ⟨i.val + t, by omega⟩
          have hr := ih r rfl
          have hb := h (show r < k from Fin.lt_def.mpr (by dsimp [r]; omega))
          omega
      have := step (j.val - i.val) j (by omega)
      omega)
  have le : site β δ (C.bottom j) + 2 * j.val < site β δ (C.bottom i) + 2 * i.val := by
    have := (C.bottom i).isLt
    have := (C.bottom j).isLt
    unfold site
    omega
  have hle : (site β δ (C.bottom j) : ℝ) + 2 * j.val <
      site β δ (C.bottom i) + 2 * i.val := by exact_mod_cast le
  linarith

theorem bottom_equal (hb : Antitone β) {i j : Fin q}
    (eq : d.lowestWeight.bottom i = d.lowestWeight.bottom j) :
    β (C.bottom i) = β (C.bottom j) := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((hb (C.bottom.monotone h.le)).eq_or_lt.resolve_right
      (fun h' ↦ (C.bottom_strict h h').ne eq.symm)).symm
  · rw [h]
  exact (hb (C.bottom.monotone h.le)).eq_or_lt.resolve_right
    (fun h' ↦ (C.bottom_strict h h').ne eq)

theorem dual_bottom (i : Fin q) :
    d.dual.entry false (d.bottomBlock i).rev = -d.lowestWeight.bottom i := by
  have eq := congrArg (fun μ : UnitaryWeight p q ↦ μ.bottom i.rev) d.dual_lowest
  change d.dual.entry false (d.bottomBlock i.rev.rev).rev = -d.lowestWeight.bottom i.rev.rev at eq
  simpa only [Fin.rev_rev] using eq

theorem dual_lower {j : Fin q} (free : RaiseFree β (C.bottom j)) :
    d.dual.LowerAt (d.bottomBlock j).rev .plus := by
  refine ⟨j.rev, ?_, ?_⟩
  · change (d.bottomBlock j.rev.rev).rev = _
    rw [Fin.rev_rev]
  rw [d.dual_lowest]
  intro i hi
  have hij : i.rev < j := Fin.rev_lt_iff.mpr hi
  simpa only [contragredient, Fin.rev_rev, neg_lt_neg_iff] using
    (show -d.lowestWeight.bottom i.rev < -d.lowestWeight.bottom j.rev.rev from
      neg_lt_neg (by rw [Fin.rev_rev]; exact C.bottom_strict hij (free _ (C.bottom.strictMono hij))))

end Position
end ClassicalFPP.SectionSeven
