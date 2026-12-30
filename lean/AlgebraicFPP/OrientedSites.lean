import ClassicalFPP.SectionSixSignedSiteProjection
import ClassicalFPP.SectionSixTypeDSiteProjection

/-! The orthogonal content formula with an arbitrary choice of signs
for the two rows, independent of the signs of the chamber. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option autoImplicit false

namespace ClassicalFPP.SectionSix

def flipBy {I : Type*} (d : I → Bool) (x : I → ℝ) : I → ℝ := fun i ↦ if d i then -x i else x i

theorem exists_signed_coordinates_last {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin (n + 1) ≃ I) (s : I → Bool) (z : Bool) :
    ∃ s' : I → Bool, s' (f (Fin.last n)) = z ∧
      orthogonalPositiveLongRoots (signedRealCoordinateBasis f s') =
        orthogonalPositiveLongRoots (signedRealCoordinateBasis f s) ∧
      orthogonalLongRho (signedRealCoordinateBasis f s') = orthogonalLongRho (signedRealCoordinateBasis f s) := by
  let s' := Function.update s (f (Fin.last n)) z
  have hp (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
      signedRealCoordinateBasis f s' i = signedRealCoordinateBasis f s i := by
    have hf : f i ≠ f (Fin.last n) := fun h ↦ hi (f.injective h)
    simp [signedRealCoordinateBasis_apply, s', hf]
  have hl : signedRealCoordinateBasis f s' (Fin.last n) = signedRealCoordinateBasis f s (Fin.last n) ∨
      signedRealCoordinateBasis f s' (Fin.last n) = -signedRealCoordinateBasis f s (Fin.last n) := by
    cases hs : s (f (Fin.last n)) <;> cases z <;> simp [signedRealCoordinateBasis_apply, s', hs]
  have hr := orthogonalPositiveLongRoots_eq_of_last_sign
    (signedRealCoordinateBasis f s) (signedRealCoordinateBasis f s') hp hl
  refine ⟨s', by simp [s'], hr, ?_⟩
  simp only [orthogonalLongRho, hr]


private theorem signed_coefficients_flip {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s d : I → Bool) (x : I → ℝ) (i : Fin n) :
    (signedRealCoordinateBasis f s).repr (flipBy d x) i =
    (signedRealCoordinateBasis f (fun u ↦ xor (s u) (d u))).repr x i := by
  rw [signedRealCoordinateBasis_coefficients, signedRealCoordinateBasis_coefficients]
  cases hs : s (f i) <;> cases hd : d (f i) <;> simp [flipBy,hd]

private theorem reconstruct {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s d : I → Bool) (b : I → ℕ) (S : Multiset ℕ) (κ t : ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    let r := signedRealCoordinateBasis f s
    let v := flipBy d (fun u ↦ (b u : ℝ) + t)
    Antitone (r.equivFun v) → (∀ i, 0 ≤ r.repr v i) →
      Antitone (fun i ↦ b (f i)) ∧ r.equivFun.symm (fun i ↦ (b (f i) : ℝ) + t) = v ∧
        r.equivFun.symm (fun i ↦ content S (κ - t) (b (f i))) =
          flipBy d (fun u ↦ content S (κ - t) (b u)) := by
  intro r v hanti hn
  let x := fun u ↦ (b u : ℝ) + t
  let s' := fun u ↦ xor (s u) (d u)
  have hx : ∀ u, 0 ≤ x u := fun u ↦ add_nonneg (Nat.cast_nonneg (b u)) ht
  have hn' : ∀ i, 0 ≤ (signedRealCoordinateBasis f s').repr x i :=
    fun i ↦ (signed_coefficients_flip f s d x i) ▸ hn i
  have hcoords (i) : r.repr v i = x (f i) :=
    (signed_coefficients_flip f s d x i).trans (signed_nonnegative_coefficients_eq f s' x hx hn' i)
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have h := hanti hij
    change r.repr v j ≤ r.repr v i at h
    rw [hcoords, hcoords] at h
    have hh : (b (f j) : ℝ) ≤ (b (f i) : ℝ) := by dsimp [x] at h; linarith
    exact_mod_cast hh
  · apply r.equivFun.injective
    funext i
    rw [LinearEquiv.apply_symm_apply]
    exact (hcoords i).symm
  apply r.equivFun.injective
  funext i
  rw [LinearEquiv.apply_symm_apply]
  change _ = (signedRealCoordinateBasis f s).repr (flipBy d _) i
  rw [signed_coefficients_flip, ← signed_content_reconstruction f s' b S κ t hκ ht hn']
  exact (congrFun ((signedRealCoordinateBasis f s').equivFun.apply_symm_apply
    (fun j ↦ content S (κ - t) (b (f j)))) i).symm

theorem oriented_sites_short_long_content_projection
    {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (f : Fin (n + 1) ≃ Fin p ⊕ Fin q) (s d : Fin p ⊕ Fin q → Bool)
    (B : LinearMap.BilinForm ℝ (Fin p ⊕ Fin q → ℝ)) (c κ t : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    let r := signedRealCoordinateBasis f s
    let b : Fin p ⊕ Fin q → ℕ := Sum.elim (site α ε) (site β δ)
    let v := flipBy d (fun u ↦ (b u : ℝ) + t)
    B = c • orthogonalCoordinateForm r →
    (∀ γ ∈ orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r, 0 ≤ B v γ) →
    IsBilinearRootProjection B (orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r)
      (v - r.equivFun.symm (fun i ↦ (((n + 1 - (i.val + 1) : ℕ) : ℝ) + κ)))
      (flipBy d (fun u ↦ content (sites α β ε δ) (κ - t) (b u))) := by
  intro r b v hB hdom
  have hd : ∀ γ ∈ orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r,
      0 ≤ orthogonalWeightFunctional r (r.equivFun v) γ := by
    intro γ hγ
    have h := hdom γ hγ
    rw [hB] at h
    change 0 ≤ c * orthogonalWeightFunctional r (r.equivFun v) γ at h
    nlinarith
  obtain ⟨hanti, hn⟩ := (orthogonal_short_long_chamber_iff r (r.equivFun v)).mp
    (by simpa only [Finset.mem_union] using hd)
  obtain ⟨hsort,hsource,htarget⟩ := reconstruct f s d b (sites α β ε δ) κ t hκ ht hanti hn
  have hρ : orthogonalLongRho r + r.equivFun.symm (fun _ ↦ κ) =
      r.equivFun.symm (fun i ↦ (((n + 1 - (i.val + 1) : ℕ) : ℝ) + κ)) := by
    apply r.equivFun.injective
    funext i
    simp only [map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, orthogonalLongRho_coordinates]
  classical
  have hp := content_projection_with_restricted_rho (ε := ε) (δ := δ) hα hβ f hsort κ t r
  dsimp only at hp
  rw [hsource, hρ, htarget] at hp
  have hpb := bilinearRootProjection_of_scaled_coordinateForm r B c hc hB _ _ _ hp
  simpa only [IsBilinearRootProjection, Finset.mem_union] using hpb

theorem oriented_sites_long_content_projection {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (f : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (s d : Fin p ⊕ Fin q → Bool) (hlast : s (f (Fin.last n)) = d (f (Fin.last n))) (t : ℝ) (ht : 0 ≤ t) :
    let r := signedRealCoordinateBasis f s
    let b : Fin p ⊕ Fin q → ℕ := Sum.elim (site α 0) (site β 0)
    let v := flipBy d (fun u ↦ (b u : ℝ) + t)
    (∀ i j, i < j → |r.repr v j| ≤ r.repr v i) →
    IsOrthogonalRootProjection r (orthogonalPositiveLongRoots r) (v - orthogonalLongRho r)
      (flipBy d (fun u ↦ content (sites α β 0 0) (-t) (b u))) := by
  intro r b v hd
  have hn : ∀ i, 0 ≤ r.repr v i := by
    intro i
    by_cases hi : i = Fin.last n
    · subst i
      rw [signedRealCoordinateBasis_coefficients, hlast]
      cases h : d (f (Fin.last n)) <;>
        simpa [v,flipBy,h] using add_nonneg (Nat.cast_nonneg (α := ℝ) (b (f (Fin.last n)))) ht
    · have hilast : i < Fin.last n := by
        have hne : i.val ≠ n := fun he ↦ hi (Fin.ext he)
        have hbound := i.isLt
        change i.val < n
        omega
      exact (abs_nonneg _).trans (hd i (Fin.last n) hilast)
  have hanti : Antitone (r.equivFun v) := by
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · subst j
      exact le_rfl
    · exact (le_abs_self _).trans (hd i j he)
  obtain ⟨hsort,hsource,htarget⟩ := reconstruct f s d b (sites α β 0 0) 0 t (le_refl 0) ht hanti hn
  rw [zero_sub] at htarget
  have hp := evenEven_content_root_projection hα hβ f hsort t ht r
  dsimp only at hp
  rw [hsource, htarget] at hp
  exact hp

end ClassicalFPP.SectionSix
