import ClassicalFPP.SectionFourOrderedWallParameters
import ClassicalFPP.SectionFourPrescribedRayOrder
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

open scoped ComplexConjugate
open WallGradeLabel ComplementaryRootSignature

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "line" i:max => (Sum.inr (Sum.inr i) : J)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "moving" S:max => (prescribedWallMovingBlocks (R := R) (j := j) S)


local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Ref" e:max S:max d:max =>
  (∀ a c : Ax, w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

/-- The dominant representative of a real determinant exponent
on each block. A negative exponent is reflected before the
positive parabolic is chosen. -/
def plateauDominantParameters {ι : Type} (t : ι → ℂ) (i : ι) : ℂ :=
  if (t i).re < 0 then -t i else t i

section
variable {ι : Type} (t : ι → ℂ)

theorem plateauDominantParameters_re (i : ι) : (plateauDominantParameters t i).re = |(t i).re| := by
  unfold plateauDominantParameters
  split
  · rename_i h
    rw [Complex.neg_re, abs_of_neg h]
  · rename_i h
    exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem plateauDominantParameters_real (ht : ∀ i, conj (t i) = t i) (i : ι) :
    conj (plateauDominantParameters t i) = plateauDominantParameters t i := by
  unfold plateauDominantParameters
  split <;> simp [ht]

theorem plateauDominantParameters_eq (h : ∀ i, 0 ≤ (t i).re) : plateauDominantParameters t = t := by
  funext i
  exact if_neg (not_lt.mpr (h i))

end

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (S : Finset (Fin b)) (t : Lemma47SplitBlock R j b → ℂ)

local notation "u" => plateauDominantParameters t

/-- The signs of the fixed coordinates are constant along the ray.
The moving coordinates are already positive. -/
theorem plateauDominantParameters_ray (hmoving : ∀ i ∈ S, 0 ≤ (t (line i)).re)
    (v : ℝ) (hv : 0 ≤ v) (i : J) :
    plateauDominantParameters (plateauTrivialLineParameters S t (v : ℂ)) i =
      plateauTrivialLineParameters S u (v : ℂ) i := by
  rcases i with i | i | i
  · simp [plateauDominantParameters, plateauTrivialLineParameters]
  · simp [plateauDominantParameters, plateauTrivialLineParameters]
  · by_cases hi : i ∈ S
    · simp [plateauDominantParameters, plateauTrivialLineParameters, hi, not_lt.mpr (hmoving i hi),
        not_lt.mpr (add_nonneg (hmoving i hi) hv)]
    · simp [plateauDominantParameters, plateauTrivialLineParameters, hi]

/-- Refinement and all strict inequalities on the closed ray.
This holds for every separated refinement of the dominant order. -/
theorem OrderedPlateauFlag.descending
    (F : OrderedPlateauFlag e S u) (hS : S.Nonempty)
    (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hm : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ i ∈ S, h ≤ (t (line i)).re)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ i, |(t (.inr (.inl i))).re| ≤ ℓ)
    (hfixed : ∀ i ∉ S, |(t (line i)).re| ≤ ℓ) :
    PrescribedRayOrder e F.grade S u ∧ Ref e S F.grade ∧
    ∃ s : ComplementaryWallSequence (orig e F.grade) (axes e S),
      ∀ i : Fin (complementaryWallTimes (orig e F.grade) (axes e S)).card,
        ∃ r : ComplementaryRootSignature J, r.Valid (moving S) ∧
          (∀ a c : Ax,
            (w (s.descendingFlag i.castSucc) a < w (s.descendingFlag i.castSucc) c ∧
              w (s.descendingWall i) a = w (s.descendingWall i) c) ↔
              r.Crosses (prescribedWallLabel e a) (prescribedWallLabel e c)) ∧
          ∀ v ≥ (0 : ℝ), r.activeThreshold m k <
            (r.activeParameter (plateauTrivialLineParameters S u (v : ℂ))).re := by
  have ht (i : J) : 0 ≤ (u i).re := by rw [plateauDominantParameters_re]; exact abs_nonneg _
  have hm' (i) (hi : i ∈ S) : h ≤ (u (line i)).re := by
    rw [plateauDominantParameters_re]
    exact (hmoving i hi).trans (le_abs_self _)
  have hp (i) : |(u (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ := by
    simpa only [plateauDominantParameters_re, abs_abs] using hplane i
  have hs (i) : |(u (.inr (.inl i))).re| ≤ ℓ := by
    simpa only [plateauDominantParameters_re, abs_abs] using hsign i
  have hf (i) (hi : i ∉ S) : |(u (line i)).re| ≤ ℓ := by
    simpa only [plateauDominantParameters_re, abs_abs] using hfixed i hi
  have hr := trivialLine_refines_moving_of_gap e S k hk u ht ℓ h hℓ hgap hm' hp hs hf
  have ho := splitAxis_order_refinement e F.positive ht F.ordered
  have href : Ref e S F.grade := fun a c hac ↦ ho a c (hr a c hac)
  obtain ⟨s, hw⟩ := F.walls hS href
  refine ⟨⟨hr, ?_⟩, href, s, fun i ↦ ?_⟩
  · intro v a c hac
    exact ho a c ((signed_order_along_ray _ _ _ hr v.val v.property
      (trivialLine_ray_weight e S u v.val) a c).mpr hac)
  obtain ⟨r, hvalid, hcross⟩ := hw i
  exact ⟨r, hvalid, hcross, fun v hv ↦
    ComplementaryRootSignature.activeParameter_re_gt k S u ℓ h v hℓ hgap hv hm hm' hp hs hf r hvalid⟩


open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


/-- The ordered standard module of the enlarged datum at the
initial parameter. The grading distinguishes equal blocks without
perturbing their characters. -/
abbrev orderedPlateauStandard (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates) :
    Representations.{0} (originalSymplecticCartanPair n).pairCoordinates :=
  lemma47SplitStandardModule e (orderedPlateauFlag e S u).grade
    (orderedPlateauFlag e S u).positive (orderedPlateauFlag e S u).injective
    (m + 1) k (fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)) H u

end ClassicalFPP.SectionFour
