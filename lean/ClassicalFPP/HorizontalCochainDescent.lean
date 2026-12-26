import ClassicalFPP.LieCochainDifferential
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 700000 in
/-- A horizontal alternating cochain is the pullback of its restriction along any quotient section. -/
theorem cochain_eq_pullback_of_horizontal (H : Submodule ℂ W)
    (s : (W ⧸ H) →ₗ[ℂ] W) (hs : ∀ y, H.mkQ (s y) = y)
    {n : ℕ} (f : Cochain W V n)
    (hhor : ∀ (v : Fin n → W) (k : Fin n), v k ∈ H → f v = 0) :
    f = (f.compLinearMap s).compLinearMap H.mkQ := by
  classical
  have hcongr (v : Fin n → W) (k : Fin n) :
      f v = f (Function.update v k (s (H.mkQ (v k)))) := by
    let d := v k - s (H.mkQ (v k))
    have hd : d ∈ H := by
      apply (Submodule.Quotient.mk_eq_zero H).mp
      change H.mkQ (v k - s (H.mkQ (v k))) = 0
      rw [map_sub, hs, sub_self]
    have hz : f (Function.update v k d) = 0 :=
      hhor _ k (by simpa only [Function.update_self] using hd)
    have he : v k = d + s (H.mkQ (v k)) := (sub_add_cancel _ _).symm
    calc
      _ = f (Function.update v k (d + s (H.mkQ (v k)))) := by rw [← he, Function.update_eq_self]
      _ = _ := by rw [f.map_update_add, hz, zero_add]
  have hreplace : ∀ t : Finset (Fin n), ∀ v : Fin n → W,
      f v = f (fun k ↦ if k ∈ t then s (H.mkQ (v k)) else v k) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro v; simp
    | @insert k t hk ih =>
      intro v
      rw [hcongr v k, ih]
      congr 1
      funext l
      by_cases hl : l = k
      · subst l
        simp [hk]
      · simp [hl]
  apply AlternatingMap.ext
  intro v
  simpa only [Finset.mem_univ, if_true, AlternatingMap.compLinearMap_apply, Function.comp_def] using
    hreplace Finset.univ v

end ClassicalFPP.LieCochain
