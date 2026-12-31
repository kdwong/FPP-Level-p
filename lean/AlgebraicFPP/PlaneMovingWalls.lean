import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularOperators

/-! The two changing orders in the exceptional deformation. The fixed
operator may have a kernel, including inside the zero block. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option pp.universes false
namespace ClassicalFPP.SectionSeven.SignedOrder

variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ} {j : Fin r}
  {a b d : Grade r}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)


/-- Only a crossing of unequal slopes needs to be invertible on the
tested compact multiplicity space. -/
def OnMovingWalls (I : Finset (Fin r)) {e : Ray → Fin r → ℝ} (T : Operators e) : Prop :=
  ∀ t a b (f : Forward (e t) a b), Adjacent a b →
    ∀ p q, Crosses a b p q → w (slope I) p ≠ w (slope I) q →
      Function.Bijective (T.operator t a b f)

theorem OnMovingWalls.bijective {I : Finset (Fin r)} {e : Ray → Fin r → ℝ} {T : Operators e}
    (hw : OnMovingWalls I T) (t : Ray)
    (hab : Respects (fun p q ↦ w (slope I) p ≠ w (slope I) q) a b)
    (f : Forward (e t) a b) : Function.Bijective (T.operator t a b f) := by
  let G : Idx → Idx → Prop := fun p q ↦ w (slope I) p ≠ w (slope I) q ∧ w (e t) p ≤ w (e t) q
  let R (z z' : Grade r) := ∀ g : Forward (e t) z z', Function.Bijective (T.operator t z z' g)
  suffices hh : R a b from hh f
  apply along_walls G R _ _ a b (fun p q hc ↦ ⟨hab p q hc,f p q hc⟩)
  · intro z u hg hj hz
    by_cases hc : ∃ p q, Crosses z u p q
    · obtain ⟨p,q,hpq⟩ := hc
      exact hw t z u hz hj p q hpq (hg p q hpq).1
    obtain ⟨L,hL⟩ := T.same t z u hz (fun p q e ↦ hc ⟨p,q,e⟩)
    rw [hL]
    exact L.bijective
  intro z u k h₁ h₂ hz hu g
  have f₁ : Forward (e t) z u := fun p q c ↦ (h₁ p q c).2
  have f₂ : Forward (e t) u k := fun p q c ↦ (h₂ p q c).2
  rw [T.cocycle _ _ _ _ f₁ f₂ g]
  exact (hu f₂).comp (hz f₁)

/-- Either evaluate all local scalar branches or use the kernel
calculation on the moving walls alone. -/
def PlaneComparisons (l : Fin r → ℕ) (j : Fin r) (I : Finset (Fin r))
    {e : Ray → Fin r → ℝ} (T : Operators e) : Prop :=
  OnPlaneWalls l j T ∨ OnMovingWalls I T

variable {T : Operators (line x (moving l x h))} (hw : PlaneComparisons l j (moving l x h) T)
  (P : Planes m l x h) (J : FirstDegree l x h j) (t : Ray)
include hw

theorem PlaneComparisons.complementary (act : Active (moving l x h) b (opposite d))
    (f : Forward (line x (moving l x h) t) b (opposite d)) :
    Factors (PlaneFactor l x h j t.val) (T.operator t b (opposite d) f) := by
  rcases hw with prev|mov
  · exact prev.complementary t act f
  have h := mov.bijective t (fun p q hc ↦ (act p q hc).ne) f
  exact Factors.equiv (LinearEquiv.ofBijective _ h)

include P J in
theorem PlaneComparisons.sorting
    (hs : Respects (fun p q ↦ w (slope (moving l x h)) q < w (slope (moving l x h)) p) d a)
    (f : Forward (line x (moving l x h) t) d a)
    (hdim : finrank ℂ (T.W d) = finrank ℂ (T.W a)) :
    Function.Bijective (T.operator t d a f) := by
  rcases hw with prev|mov
  · exact prev.sorting P J t hs f hdim
  exact mov.bijective t (fun p q hc ↦ (hs p q hc).ne') f

#print axioms OnMovingWalls.bijective
#print axioms PlaneComparisons.sorting
#print axioms PlaneComparisons.complementary
end ClassicalFPP.SectionSeven.SignedOrder
