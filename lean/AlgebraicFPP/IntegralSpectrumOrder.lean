import AlgebraicFPP.IntegralBlockFactors
import ClassicalFPP.SectionSixMatchedSpectrum

/-! Recovering the line characters up to relabelling in §6.2. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSix

private theorem match_split_data {m n : ℕ}
    (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (x x' : Fin n → ℝ) (y y' : Fin m → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, 0 ≤ y' i)
    (h : ∀ f : ℝ → ℝ → ℕ, (∀ z, f z 0 = 0) →
      (∑ i, f 0 (x i)) + (∑ i, (f (c i) (y i) + f (c i) (-y i))) =
      (∑ i, f 0 (x' i)) + (∑ i, (f (c i) (y' i) + f (c i) (-y' i)))) :
    (∃ p : Equiv.Perm (Fin n), ∀ i, x' (p i) = x i) ∧
    (∃ q : Equiv.Perm (Fin m), ∀ i, c (q i) = c i ∧ y' (q i) = y i) := by
  constructor
  · have hl (f : ℝ → ℝ → ℕ) (hf : ∀ z, f z 0 = 0) :
        ∑ i, f 0 (x i) = ∑ i, f 0 (x' i) := by
      simpa only [if_true, fun i ↦ (hc i).ne', if_false, add_zero, Finset.sum_const_zero]
        using h (fun z w ↦ if z = 0 then f 0 w else 0) (by simp [hf])
    obtain ⟨p,hp⟩ := match_exponents (fun _ ↦ 0) x (fun _ ↦ 0) x' (fun _ ↦ rfl) hl
    exact ⟨p,fun i ↦ (hp i).2⟩
  refine match_exponents c y c y' (fun _ ↦ rfl) ?_
  intro f hf
  let g := fun z w ↦ if z = 0 ∨ w < 0 then 0 else f z w
  have hg (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∑ i, (g (c i) (w i) + g (c i) (-w i)) = ∑ i, f (c i) (w i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hw i).eq_or_lt with hi|hi
    · simp [g, ← hi, hf]
    simp [g,(hc i).ne',hi.not_gt,hi]
  have he := h g (by simp [g,hf])
  rw [hg y hy,hg y' hy'] at he
  simpa [g] using he

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {hβ : Antitone β} {hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε}
  {v : FullIndex a b ε δ → ℝ}

local notation "row" => smallRow β (zeroLength α) ε δ

/-- The inducing sign follows its real axis. A plane retains its degree. -/
def Exponents.relabel {s : ℕ} {lam : Weight s} (ν : Exponents lam δ)
    (p : Equiv.Perm (Fin (2 * s + δ - 2 * planeRank lam)))
    (q : Equiv.Perm (Fin (planeRank lam))) : Exponents lam δ where
  x := ν.x ∘ p
  y := ν.y ∘ q
  lines i := ν.lines (p i)
  planes i := ν.planes (q i)
  odd := ν.odd.map p.symm.toEmbedding
  count := (Finset.card_map _).trans ν.count

/-- An arbitrary labelling of the same spectrum is obtained from the
given inducing data by permuting lines and planes of like degree, once
its provisional line signs are replaced by the transported character. -/
theorem RetainedSpectrum.relabel {ν ν₀ : Exponents (row) δ}
    (hs : RetainedSpectrum α β ε δ (retainedDatum hβ hd ν) v)
    (h₀ : RetainedSpectrum α β ε δ (retainedDatum hβ hd ν₀) v) :
    ∃ p, ∃ q : Equiv.Perm (Fin (planeRank (row))), (∀ i, planeDegrees (row) (q i) = planeDegrees (row) i) ∧
      ∃ o ho, ν.signs o ho = ν₀.relabel p q := by
  let R := retainedDatum hβ hd ν
  obtain ⟨⟨p,hp⟩,q,hq⟩ := match_split_data R.center (fun i ↦ (R.center_bounds i).1)
    ν.x ν₀.x ν.y ν₀.y ν.planes ν₀.planes
    (fun f hf ↦ (hs f hf).trans (h₀ f hf).symm)
  refine ⟨p,q,?_,_,(ν₀.relabel p q).count,?_⟩
  · intro i
    have he := (hq i).1
    unfold IntegralDatum.center at he
    have he' : (R.l (q i) : ℝ) = R.l i := by linarith
    exact_mod_cast (show (planeDegrees (row) (q i) : ℝ) = planeDegrees (row) i from he')
  have hx : ν.x = ν₀.x ∘ p := funext fun i ↦ (hp i).symm
  have hy : ν.y = ν₀.y ∘ q := funext fun i ↦ (hq i).2.symm
  unfold Exponents.signs Exponents.relabel
  congr 1

variable {A₀ g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P}

/-- It suffices to construct the ordinary series for the orderings of
one inducing character. The signs in any other enumeration are then
obtained by transport, including when exponents are repeated or zero. -/
theorem OrdinarySigns.of_relabelling {ν₀ : Exponents (row) δ}
    (h₀ : RetainedSpectrum α β ε δ (retainedDatum hβ hd ν₀) v)
    (h : ∀ p (q : Equiv.Perm (Fin (planeRank (row)))),
      (∀ i, planeDegrees (row) (q i) = planeDegrees (row) i) →
      let R := retainedDatum hβ hd (ν₀.relabel p q)
      (∃ I, R.Admissible I) → R.OrdinarySeries e X μ h23 α β ε δ) :
    OrdinarySigns e X μ h23 hβ hd v := by
  intro ν hs hm
  obtain ⟨p,q,hq,o,ho,he⟩ := RetainedSpectrum.relabel hs h₀
  refine ⟨o,ho,?_⟩
  rw [he]
  apply h p q hq
  rw [← he]
  obtain ⟨I,hI⟩ := hm
  exact ⟨I,hI.nonempty,hI.fixed_zero,hI.sphere,hI.sum,hI.line,hI.plane⟩

#print axioms RetainedSpectrum.relabel
#print axioms OrdinarySigns.of_relabelling

end ClassicalFPP.SectionSix
