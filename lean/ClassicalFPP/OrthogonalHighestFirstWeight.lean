import ClassicalFPP.OrthogonalHighestSpectralBound
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import Mathlib.Tactic.Ring

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Matrix Module LieModule Langlands.RealCoveringGroups
open scoped BigOperators

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)
  {r : ℕ} (p : Fin r ↪ J) (h : J → ℝ)

include ho in
theorem paired_positive_coordinates_cover
    (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hsurj : ∀ x, 0 < h x → ∃ i, p i = x) (x : J) :
    (∃ i, p i = x) ∨ (∃ i, opp (p i) = x) ∨ opp x = x := by
  by_cases hx : 0 < h x
  · exact Or.inl (hsurj x hx)
  by_cases hn : h x < 0
  · obtain ⟨i, hi⟩ := hsurj (opp x) (by rw [hh]; linarith)
    exact Or.inr (Or.inl ⟨i, by rw [hi, ho]⟩)
  · right; right
    apply hinj
    rw [hh]
    linarith

theorem paired_first_height_max
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hanti : StrictAnti (h ∘ p)) (hr : 1 ≤ r) (x : J) :
    h x ≤ h (p ⟨0, hr⟩) := by
  by_cases hx : 0 < h x
  · obtain ⟨i, rfl⟩ := hsurj x hx
    apply hanti.antitone
    change 0 ≤ i.val
    exact Nat.zero_le _
  · exact (le_of_not_gt hx).trans (hpos ⟨0, hr⟩).le

local notation "𝔤[" σ "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix σ)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule 𝔤[opp] V] [lieV : LieModule ℂ 𝔤[opp] V] [irV : LieModule.IsIrreducible ℂ 𝔤[opp] V]

include ho lieV irV

/-- The first paired highest-weight coordinate bounds every eigenvalue of its original Cartan operator. -/
theorem paired_highestWeight_first_upper
    (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hanti : StrictAnti (h ∘ p)) (hr : 1 ≤ r) (weight : Fin r → ℂ)
    (v : V) (hv : v ≠ 0)
    (hw : ∀ i, ⁅orthogonalPairingRootVector opp ho (p i) (p i), v⁆ = weight i • v)
    (hp : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (u : ℂ) (w : V) (hne : w ≠ 0)
    (hu : ⁅orthogonalPairingRootVector opp ho (p ⟨0, hr⟩) (p ⟨0, hr⟩), w⁆ = u • w) :
    u.re ≤ (weight ⟨0, hr⟩).re := by
  classical
  let x := p ⟨0, hr⟩
  have hmax (y : J) : h y ≤ h x := paired_first_height_max p h hpos hsurj hanti hr y
  have hmin (y : J) : h (opp x) ≤ h y := by
    have hm := hmax (opp y)
    rw [hh] at hm ⊢
    linarith
  have hx : opp x ≠ x := by
    intro he
    have hn := hh x
    rw [he] at hn
    linarith [hpos ⟨0, hr⟩]
  let g (y : J) : ℝ := (if y = x then 1 else 0) - (if y = opp x then 1 else 0)
  have hg (y : J) : g (opp y) = -g y := by
    have h₁ : opp y = x ↔ y = opp x := by
      constructor
      · intro he
        have he' := congrArg opp he
        rw [ho y] at he'
        exact he'
      · intro he
        rw [he, ho x]
    simp only [g, h₁, ho.injective.eq_iff]
    ring
  have hmono (y z : J) (hyz : h y < h z) : g y ≤ g z := by
    have hyx : y ≠ x := by intro he; rw [he] at hyz; exact (not_lt_of_ge (hmax z)) hyz
    have hzo : z ≠ opp x := by intro he; rw [he] at hyz; exact (not_lt_of_ge (hmin y)) hyz
    by_cases hyo : y = opp x <;> by_cases hzx : z = x <;>
      norm_num [g, hyx, hzo, hyo, hzx, hx, hx.symm]
  let G : 𝔤[opp] := orthogonalPairingDiagonal opp ho (fun y ↦ (g y : ℂ)) (by
    intro y; rw [hg, Complex.ofReal_neg])
  have hG : G = orthogonalPairingRootVector opp ho x x := by
    apply Subtype.ext
    change Matrix.diagonal (fun y ↦ (g y : ℂ)) = _
    rw [orthogonalPairingRootVector_eq_diagonal]
    apply congrArg Matrix.diagonal
    funext y
    by_cases hyx : y = x <;> by_cases hyo : y = opp x <;> simp [g, hyx, hyo, hx, hx.symm]
  have hq (i j : Fin r) : p i ≠ opp (p j) := by
    intro he
    have hn := hh (p j)
    rw [← he] at hn
    linarith [hpos i, hpos j]
  have hd (a : J → ℂ) (ha : ∀ y, a (opp y) = -a y) :
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v := by
    refine ⟨∑ i, a (p i) * weight i, ?_⟩
    rw [orthogonalPairingDiagonal_eq_sum_coordinates ho p hq
      (paired_positive_coordinates_cover opp ho p h hh hinj hsurj) a ha]
    exact lie_eq_sum_smul_of_jointEigenvector
      (fun i ↦ orthogonalPairingRootVector opp ho (p i) (p i)) (a ∘ p) weight v hw
  apply orthogonal_highest_diagonal_weight_upper opp ho h hh hinj g hg hmono
    v hv hd hp (weight ⟨0, hr⟩) u w hne
  · change ⁅G, v⁆ = weight ⟨0, hr⟩ • v
    rw [hG]
    exact hw ⟨0, hr⟩
  · change ⁅G, w⁆ = u • w
    rw [hG]
    exact hu

end ClassicalFPP
