import ClassicalFPP.SectionFourTrivialDescendingWallSequence
import ClassicalFPP.SectionFourTrivialComplementaryParameters

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "D" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "line" i => (Sum.inr (Sum.inr i) : J)

/-- There is a descending sequence of simple complementary walls.
Each wall has the signed parameter of its actual crossing, and this
parameter lies strictly above its corresponding rank-one threshold
throughout the deformation. -/
theorem exists_prescribedDescendingWallParameters
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (hS : S.Nonempty)
    (k : Fin R → ℕ) (t : J → ℂ) (ℓ h : ℝ)
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hm : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ i ∈ S, h ≤ (t (line i)).re)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ i, |(t (.inr (.inl i))).re| ≤ ℓ)
    (hfixed : ∀ i ∉ S, |(t (line i)).re| ≤ ℓ) :
    let E := S.map (plateauTrivialLineAxis e)
    ∃ (d : J → ℝ) (_ : ∀ i, 0 < d i) (_ : Function.Injective d),
      let x := lemma47SplitAxis I e d
      (∀ i j : D, w (trivialLineMovingGrading E) i < w (trivialLineMovingGrading E) j → w x i < w x j) ∧
      ∃ s : ComplementaryWallSequence x E,
        ∀ i : Fin (complementaryWallTimes x E).card,
          ∃ r : ComplementaryRootSignature J,
            r.Valid (prescribedWallMovingBlocks (R := R) (j := j) S) ∧
            (∀ a b : D,
              (w (s.descendingFlag i.castSucc) a < w (s.descendingFlag i.castSucc) b ∧
                w (s.descendingWall i) a = w (s.descendingWall i) b) ↔
                r.Crosses (prescribedWallLabel e a) (prescribedWallLabel e b)) ∧
            ∀ v ≥ (0 : ℝ), r.activeThreshold m k <
              (r.activeParameter (plateauTrivialLineParameters S t (v : ℂ))).re := by
  intro E
  obtain ⟨d, hd, he, href, ⟨⟨s, hs⟩⟩⟩ := exists_prescribedWallSequence e S hS
  refine ⟨d, hd, he, href, s, fun i ↦ ?_⟩
  obtain ⟨r, hr, hcross⟩ := hs i.rev
  refine ⟨r, hr, ?_, fun v hv ↦ ?_⟩
  · intro a b
    simpa only [ComplementaryWallSequence.descendingFlag, ComplementaryWallSequence.descendingWall,
      Fin.rev_castSucc] using hcross a b
  · exact ComplementaryRootSignature.activeParameter_re_gt k S t ℓ h v
      hℓ hgap hv hm hmoving hplane hsign hfixed r hr

end ClassicalFPP.SectionFour
