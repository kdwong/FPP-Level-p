import ClassicalFPP.SectionEightPlane

/-! Comparing the derivatives of the normalized character section. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n
open Signed RankOneTransition
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t c : ℝ}

/-- The normalized intertwining maps in area coordinates. The real-diagonal
difference in the two-plane factor is twice the reduced-norm difference.
The end coefficient is measured in the normalization c = 1/2 + δ + ε t. -/
structure PlaneOperators (n : ℕ) (c : ℝ) where
  pair : Fin n → ℝ → Module.End ℝ (Fin (n+1) → ℝ)
  last : ℝ → Module.End ℝ (Fin (n+1) → ℝ)
  pair_fixed (i : Fin n) (u : ℝ) (hu : 0 ≤ u) (f : Fin (n+1) → ℝ) (h : f i.castSucc = f i.succ) :
    pair i u f = f
  last_fixed (u : ℝ) (hu : 0 ≤ u) (f : Fin (n+1) → ℝ) (h : f (Fin.last n) = 0) : last u f = f
  pair_diff (i : Fin n) (u : ℝ) (hu : 0 ≤ u) :
    pair i u ((4 + 2*u) • (plane i.castSucc - plane i.succ)) =
      (4 - 2*u) • (plane i.castSucc - plane i.succ)
  last_diff (u : ℝ) (hu : 0 ≤ u) : last u ((c+u) • plane (Fin.last n)) = (c-u) • plane (Fin.last n)
  normalized : Signed n → (Fin (n+1) → ℝ) → Module.End ℝ (Fin (n+1) → ℝ)
  identity (ξ : Fin (n+1) → ℝ) (hξ : Antitone ξ) (h₀ : ∀ j, 0 ≤ ξ j) :
    normalized (neutral n) ξ = LinearMap.id
  pair_comp (w : Signed n) (i : Fin n) (hi : act w label i.castSucc < act w label i.succ)
    (ξ : Fin (n+1) → ℝ) (hξ : Antitone ξ) (h₀ : ∀ j, 0 ≤ ξ j) :
    normalized w ξ = (pair i (act w ξ i.succ - act w ξ i.castSucc)).comp
      (normalized (swap w i) ξ)
  last_comp (w : Signed n) (hi : act w label (Fin.last n) < 0)
    (ξ : Fin (n+1) → ℝ) (hξ : Antitone ξ) (h₀ : ∀ j, 0 ≤ ξ j) :
    normalized w ξ = (last (-act w ξ (Fin.last n))).comp (normalized (flip w) ξ)

namespace PlaneOperators
variable (F : PlaneOperators n c)

theorem pair_eq (i : E) (u : ℝ) (hu : 0 ≤ u) :
    F.pair i u = operator (pairReflection i) 2 u := by
  apply eq_operator (pairReflection_twice i) _ _ (by linarith)
  · intro f hf
    apply F.pair_fixed i u hu
    have h : f (adjacent i i.castSucc) = f i.castSucc := congrFun hf i.castSucc
    simpa [adjacent] using h.symm
  intro f hf
  have h := F.pair_diff i u hu
  rw [map_smul,show 4 + 2*u = 2 * (2+u) by ring,show 4 - 2*u = 2 * (2-u) by ring,
    mul_smul,mul_smul] at h
  have he := smul_right_injective (I → ℝ) (by norm_num : (2 : ℝ) ≠ 0) h
  rw [pair_anti i f hf,map_smul,smul_comm (2+u),he,smul_comm (2-u)]

theorem last_eq (hc : 0 ≤ c) (u : ℝ) (hu : c < u) :
    F.last u = operator endReflection c u := by
  apply eq_operator endReflection_twice _ _ (by linarith)
  · intro f hf
    apply F.last_fixed u (hc.trans hu.le)
    have h : lastChange f l = f l := congrFun hf l
    rw [lastChange,if_pos rfl] at h
    linarith
  intro f hf
  have h := F.last_diff u (hc.trans hu.le)
  rw [map_smul] at h
  rw [end_anti f hf,map_smul,smul_comm (c+u),h,smul_comm (c-u)]

/-- Restriction to the ray with the chosen moving indices. -/
def along (hc : 0 ≤ c) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i) (hz : Antitone (speed S)) :
    AreaOperators x S c (I → ℝ) where
  area := LinearMap.id
  faithful := Function.injective_id
  R := pairReflection
  L := endReflection
  involutive := pairReflection_twice
  last_involutive := endReflection_twice
  permutes _ _ := rfl
  changes _ := rfl
  T u := F.last (max u 0)
  fixed_end u f hf := by
    apply F.last_fixed _ (le_max_right _ _)
    have h : lastChange f l = f l := congrFun hf l
    rw [lastChange,if_pos rfl] at h
    linarith
  regular_end u hu := by rw [max_eq_left (hc.trans hu.le),F.last_eq hc u hu]
  A w s := F.normalized w (ray x S s)
  identity s hs := F.identity _ (ray_order hx hz hs) (ray_nonneg hn S hs)
  pair w i hi s hs := by
    have hξ := ray_order hx hz hs
    have h₀ := ray_nonneg hn S hs
    have he : act w (ray x S s) i.succ - act w (ray x S s) i.castSucc =
        pairParameter x S w i s := by rw [act_ray,act_ray,pairParameter]; ring
    rw [F.pair_comp w i hi _ hξ h₀,F.pair_eq _ _ (sub_nonneg.mpr (act_mono hξ h₀ w _ _ hi.le)),he]
  last w hi s hs := by
    have h₀ := ray_nonneg hn S hs
    have he : -act w (ray x S s) l = endParameter x S w s := by
      rw [act_ray,endParameter]; ring
    rw [F.last_comp w hi _ (ray_order hx hz hs) h₀,← he,
      max_eq_left (neg_nonneg.mpr (act_last_nonpos h₀ w hi))]

end PlaneOperators
end ClassicalFPP.SectionEight
