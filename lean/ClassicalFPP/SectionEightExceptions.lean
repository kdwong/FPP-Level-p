import ClassicalFPP.SectionSixChainSteps
import AlgebraicFPP.UnitaryChainSigns

/-! Spectral separation with exceptional blocks on a positive chain. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum

variable {p q : ℕ} {d : UnitaryBlockDatum p q} {s ℓ h : ℝ}

/-- The block whose compact coordinate decreases. -/
def lowerIndex (d : UnitaryBlockDatum p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :=
  if ε = .plus then d.bottomBlock j else d.topBlock i

/-- The upper endpoint of the translated block does not exceed ℓ. -/
def Low (d : UnitaryBlockDatum p q) (s ℓ : ℝ) (k : Fin d.length) : Prop :=
  (d.block k).content ≤ s + ℓ ∧ ∀ i, (d.block k).content + (d.block k).exponent i ≤ s + ℓ

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}
  {W : LowerBoundary d s}
  (L : F.ChainSigns) (hd : d.IsValid) (chain : d.IsFundamental)
  (norm : F.Normalized d H)
  (excl : ∀ ε i j, F.DirectionalWitness d H ε i j →
    W.blocked (if ε = .plus then false else true) (lowerIndex d ε i j) ∨
      Low d s ℓ (lowerIndex d ε i j))

include excl in
theorem blocked_or_low {a b : Fin d.length} {r : Bool}
    (w : F.AtEnds d H a b r) : W.blocked (!r) a ∨ Low d s ℓ a := by
  obtain ⟨i,j,dir,_,wit⟩ := w
  have h := excl _ _ _ wit
  cases r
  · exact (show d.topBlock i = a from dir.1) ▸
      (show W.blocked true (d.topBlock i) ∨ Low d s ℓ (d.topBlock i) from h)
  exact (show d.bottomBlock j = a from dir.2) ▸
    (show W.blocked false (d.bottomBlock j) ∨ Low d s ℓ (d.bottomBlock j) from h)

include L hd chain norm excl in
/-- Spectral separation on a fundamental chain. At an exceptional lower
endpoint, the centre is low and no exponent reaches the upper component. -/
theorem ordinary_with_exceptions (hℓ : 0 ≤ ℓ) (width : ℓ + 1 < h)
    (pos : ∀ k, s < (d.block k).content)
    (avoid : ∀ x ∈ d.spectrum, |x - s| ≤ ℓ ∨ h ≤ |x - s|) :
    ((∀ k, (d.block k).content ≤ s + ℓ) ∧ ∀ x ∈ d.spectrum, |x - s| ≤ ℓ) ∨
    ((∀ k, s + h ≤ (d.block k).content) ∧ ∀ x ∈ d.spectrum, h ≤ x - s) := by
  have gap : d.AvoidsGap (s + ℓ) (s + h) := by
    refine ⟨by linarith, fun x hx ↦ ?_⟩
    rcases avoid x hx with hl | hu
    · exact .inl (by linarith [(abs_le.mp hl).2])
    rcases le_abs.mp hu with ht | ht
    · exact .inr (by linarith)
    exact .inl (by linarith)
  rcases d.center_cases hd chain gap.1 with ⟨k,lo,hi⟩ | low | high
  · obtain ⟨t,r,lt,th,fits,free,ok⟩ := W.interior hd gap
      (fun r j hj rect ↦ by linarith [W.rectangle r j hj rect]) lo hi
    have w := L.balanced hd norm fits free (d.interior_exponents hd gap lt th)
    exact (lt.not_ge ((blocked_or_low excl w).resolve_left ok).1).elim
  · have upper (k : Fin d.length) : ¬d.Reaches k (s + h) := by
      intro hit
      obtain ⟨r,lower,ok⟩ := W.lower hd (paired_of_reaches hit)
      obtain ⟨a,b,ka,ab,ha,flat,free,stop⟩ :=
        d.exterior_interval hd hit (d.strictBelow_of_lower hd r lower)
      have w := L.crossing hd chain norm gap low ab ha (d.flat_tail ka flat) free stop
      have no := ((blocked_or_low excl w).resolve_left (ok a ka)).2
      obtain ⟨i,hi⟩ := ha
      linarith [no i]
    left
    refine ⟨low, ?_⟩
    rintro _ ⟨k, ⟨i, rfl | rfl⟩ | ⟨_, rfl⟩⟩
    · have hx := (gap.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right
        (fun he ↦ upper k ⟨i, he⟩)
      exact abs_le.mpr ⟨by linarith [pos k, (hd.1 k).2.2.2 i], by linarith⟩
    · have hx := (gap.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right
        (fun he ↦ upper k ⟨i, he⟩)
      exact abs_le.mpr ⟨by linarith [pos k], by linarith [(hd.1 k).2.2.2 i]⟩
    exact abs_le.mpr ⟨by linarith [pos k], by linarith [low k]⟩
  have only : W.OnlyBlocked F H := by
    intro ε i j hw
    exact (excl ε i j hw).resolve_right fun h ↦
      (by linarith [high (lowerIndex d ε i j),h.1])
  exact LowerBoundary.ordinary L hd chain norm only hℓ width pos avoid

end ClassicalFPP.SectionEight
