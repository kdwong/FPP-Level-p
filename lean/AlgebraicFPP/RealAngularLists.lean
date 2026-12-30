import AlgebraicFPP.RealPlaneDegrees

/-! The two parity lists for the residual real factor and the two
oppositely shifted lists of each positive angular degree. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionNine.TypeBD

variable {n N : ℕ} {odd : Bool}
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

open Rows
variable {μ : Fin N → ℕ} (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)
local notation "I" => Fin (N - column μ 2)

open PlaneIndices
local notation "c" => column μ 2
local notation "hc" => large_planes hN hm

def realSpectrum (u : (I) → ℝ) (j : J) :=
  u (label hN hc j) / (realKind (realDegrees μ (label hN hc j))).scale +
    planeEntries (angularRow (planeRow hN μ)) j

theorem degree_entry (b : Bool) (i : I) :
    planeEntries (angularRow (planeRow hN μ)) (entry hN hc b i) =
      if b then (realKind (realDegrees μ i)).center else -(realKind (realDegrees μ i)).center := by
  rw [slot_degree hN hm]
  simp only [label_entry]
  by_cases hi : i.val < c
  · rw [PlaneIndices.sign hN hc i hi]
  · have hl := mt (degree_large hm i).mp hi
    simp [realKind,hl,FactorKind.center]

theorem real_shift (k : ℕ) : (realKind k).shift = (realKind k).center := by
  unfold realKind
  split <;> rfl

def realLists {u : Fin (N - column μ 2) → ℝ} (hu : SymmetricExponents (realDegrees μ) u) :
    AngularLists (realDegrees μ) u realKind (realSpectrum hN hm u)
      (planeEntries (odd := odd) (angularRow (planeRow hN μ))) where
  paired := hu
  slot := entry hN hc
  cover j := ⟨positive j,label hN hc j,PlaneIndices.cover hN hc j⟩
  spectrum b i := by
    unfold realSpectrum
    rw [label_entry hN hc, degree_entry hN hm b i, real_shift (realDegrees μ i)]
  angular := degree_entry hN hm

/-- A real degree of parity zero or one has only one coordinate in the
diagonal list. It is fixed by the sign reversal and hence has value zero
on every compact grading obtained from the separation argument. -/
theorem zero_single (z : (J) → ℝ)
    (hz : ∀ i : I, z (entry hN hc false i) = -z (entry hN hc true i))
    (j : J) (hj : c ≤ (label hN hc j).val) : z j = 0 := by
  have he := (shared hN hc _ hj (positive j)).symm.trans (PlaneIndices.cover hN hc j)
  have hs := hz (label hN hc j)
  rw [shared hN hc _ hj false,he] at hs
  linarith

theorem compact_entries {u : Fin (N - column μ 2) → ℝ}
    (hu : SymmetricExponents (realDegrees μ) u)
    (z : (J) → ℝ) (hz : ∀ k b i j, z ((realLists hN hm hu).data.index k (!b) i) =
      -z ((realLists hN hm hu).data.index k b j)) :
    (∀ i, z (.inr (.inr i)) = -z (.inr (.inl i))) ∧ (∀ i, z (.inl i) = 0) := by
  have hs : ∀ i : I, z (entry hN hc false i) = -z (entry hN hc true i) :=
    (realLists hN hm hu).opposite z hz
  have hn := large_planes hN hm
  constructor
  · intro i
    by_cases hi : i.val < c
    · have he : label hN hc (.inr (.inr i)) = label hN hc (.inr (.inl i)) :=
        Fin.ext (if_pos hi)
      have hleft := PlaneIndices.cover hN hc (.inr (.inr i))
      have hright := PlaneIndices.cover hN hc (.inr (.inl i))
      rw [he] at hleft
      have hh := hs (label hN hc (.inr (.inl i)))
      change entry hN hc false _ = _ at hleft
      change entry hN hc true _ = _ at hright
      rwa [hleft,hright] at hh
    have hl : c ≤ (label hN hc (.inr (.inr i))).val := by
      simp only [label,if_neg hi]
      omega
    rw [zero_single hN hm z hs _ hl,zero_single hN hm z hs (.inr (.inl i)) (le_of_not_gt hi),
      neg_zero]
  · intro i
    apply zero_single hN hm z hs
    simp only [label]
    omega

end ClassicalFPP.SectionNine.TypeBD
