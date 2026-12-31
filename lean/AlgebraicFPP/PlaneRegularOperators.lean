import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDeformationWalls
import AlgebraicFPP.SpinChamberOperators

/-! Regularity on the compact multiplicity spaces in the exceptional
mixed signature case. All operators in the proof are taken in the
forward direction. Invertibility for sorting is asserted only on the
specified compact multiplicity spaces. -/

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

/-- Restriction of the rank-one operators to the occurring compact
branches, with no invertibility or rank assumption. -/
def OnPlaneWalls (l : Fin r → ℕ) (j : Fin r) {e : Ray → Fin r → ℝ}
    (T : Operators e) : Prop :=
  ∀ t a b (h : Forward (e t) a b), Adjacent a b →
    ∀ p q, Crosses a b p q →
      Factors (PlaneWall l j (e t) p q) (T.operator t a b h)

/-- Subdivide a chamber change while retaining the nonnegative parameter
condition and a second condition on the crossed roots. -/
theorem OnPlaneWalls.factors {e : Ray → Fin r → ℝ} {T : Operators e}
    (hw : OnPlaneWalls l j T) (t : Ray) (H : Idx → Idx → Prop) (Φ : Branches)
    (wall : ∀ p q, H p q → w (e t) p ≤ w (e t) q →
      ∀ D u, PlaneWall l j (e t) p q D u → Φ D u)
    (hab : Respects H a b) (f : Forward (e t) a b) :
    Factors Φ (T.operator t a b f) := by
  let G : Idx → Idx → Prop := fun p q ↦ H p q ∧ w (e t) p ≤ w (e t) q
  let R (z z' : Grade r) := ∀ g : Forward (e t) z z', Factors Φ (T.operator t z z' g)
  suffices hh : R a b from hh f
  apply along_walls G R _ _ a b (fun p q hc ↦ ⟨hab p q hc,f p q hc⟩)
  · intro z u hg hj hz
    by_cases hc : ∃ p q, Crosses z u p q
    · obtain ⟨p,q,hpq⟩ := hc
      exact (hw t z u hz hj p q hpq).imp (wall p q (hg p q hpq).1 (hg p q hpq).2)
    obtain ⟨L,hL⟩ := T.same t z u hz (fun p q e ↦ hc ⟨p,q,e⟩)
    rw [hL]
    exact .equiv L
  intro z u k h₁ h₂ hz hu g
  have f₁ : Forward (e t) z u := fun p q c ↦ (h₁ p q c).2
  have f₂ : Forward (e t) u k := fun p q c ↦ (h₂ p q c).2
  rw [T.cocycle _ _ _ _ f₁ f₂ g]
  exact .comp (hu f₂) (hz f₁)

variable {T : Operators (line x (moving l x h))} (hw : OnPlaneWalls l j T)
  (P : Planes m l x h) (J : FirstDegree l x h j) (t : Ray)

include hw

theorem OnPlaneWalls.complementary (act : Active (moving l x h) b (opposite d))
    (f : Forward (line x (moving l x h) t) b (opposite d)) :
    Factors (PlaneFactor l x h j t.val) (T.operator t b (opposite d) f) :=
  OnPlaneWalls.factors (a := b) (b := opposite d) (T := T) hw t
    (fun p q ↦ w (slope (moving l x h)) p < w (slope (moving l x h)) q) (PlaneFactor l x h j t.val)
    (fun p q hs _ D u ↦ active_plane (p := p) (q := q) (j := j) (v := t.val)
      (D := D) (u := u) (x := x) (l := l) (h := h) hs) act f

include P J

theorem OnPlaneWalls.injective (act : Active (moving l x h) b (opposite d))
    (f : Forward (line x (moving l x h) t) b (opposite d)) :
    Function.Injective (T.operator t b (opposite d) f) :=
  (hw.complementary t act f).injective (fun _ _ hD ↦ hD.regular P J t.property)

/-- The compact spaces of the two orders have the same dimension by
restriction to the common compact Levi. Each intervening exchange
is regular and injective on the tested types, including at equality. -/
theorem OnPlaneWalls.sorting
    (hs : Respects (fun p q ↦ w (slope (moving l x h)) q < w (slope (moving l x h)) p) d a)
    (f : Forward (line x (moving l x h) t) d a)
    (hdim : finrank ℂ (T.W d) = finrank ℂ (T.W a)) :
    Function.Bijective (T.operator t d a f) := by
  have H : Factors (Inversion l x h j t.val) (T.operator t d a f) :=
    OnPlaneWalls.factors (a := d) (b := a) (T := T) hw t
      (fun p q ↦ w (slope (moving l x h)) q < w (slope (moving l x h)) p) (Inversion l x h j t.val)
      (fun p q e hy D u ↦ sorting_plane (p := p) (q := q) (j := j)
        (D := D) (u := u) P t.property e hy) hs f
  have hi := H.injective (fun _ u hD ↦ (hD.normalized P J t.property).regular u)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

#print axioms OnPlaneWalls.factors
#print axioms OnPlaneWalls.complementary
#print axioms OnPlaneWalls.injective
#print axioms OnPlaneWalls.sorting

end ClassicalFPP.SectionSeven.SignedOrder
