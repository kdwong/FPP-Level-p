import AlgebraicFPP.AngularFactors
import AlgebraicFPP.AngularWeights
import Mathlib.Tactic.Abel

/-! Passage of an evaluation through a single real root. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Write L = (E-F)/i and R± = H ± i(E+F) in a real root triple.
An evaluation with H acting by s+1 and E acting by zero satisfies
these two identities. -/
def Equations (L U B : End ℂ V) (s : ℂ) (e : V →ₗ[ℂ] W) : Prop :=
  (∀ v, e (U v) = (s+1) • e v + e (L v)) ∧
    (∀ v, e (B v) = (s+1) • e v - e (L v))

variable {D : Set ℂ} {s : ℂ} (F : Factors D s)
  {L U B : End ℂ V} (h : Weights L D)
  {e : V →ₗ[ℂ] W}

include F h in
/-- The multiplier changes the equations for the positive root into
those for the negative root. The latter has coroot -H and raising
and lowering generators -R± with unchanged angular generator. -/
theorem Equations.change (he : Equations L U B s e)
    (hu : ∀ v, L (U v) = U (L v) + (2 : ℂ) • U v)
    (hb : ∀ v, L (B v) = B (L v) - (2 : ℂ) • B v) :
    Equations L (-U) (-B) (-s) (e.comp (h.multiplier F.value)) := by
  constructor
  · intro v
    induction v using h.induction with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, map_add, map_add, smul_add]
      abel
    | mem z hz v hv =>
      have hu' : L (U v) = (z+2) • U v := by rw [hu, hv, map_smul, add_smul]
      have he' : e (U v) = (s + 1 + z) • e v := by
        rw [he.1, hv, map_smul, ← add_smul]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, hv, map_smul,
        h.multiplier_apply F.value z hv, h.multiplier_apply F.value _ hu', he', smul_smul]
      rw [F.up z hz, ← neg_smul, ← add_smul]
      congr 1
      ring
  · intro v
    induction v using h.induction with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, map_add, map_add, smul_add]
      abel
    | mem z hz v hv =>
      have hb' : L (B v) = (z-2) • B v := by rw [hb, hv, map_smul, sub_smul]
      have he' : e (B v) = (s + 1 - z) • e v := by
        rw [he.2, hv, map_smul, sub_smul]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, hv, map_smul,
        h.multiplier_apply F.value z hv, h.multiplier_apply F.value _ hb', he', smul_smul]
      rw [F.down z hz, ← neg_smul, ← sub_smul]
      congr 1
      ring

include h in
/-- Relations given by a family of operators stable under
commutator with L are preserved. This applies to the other
nilpotent root spaces and to the Cartan hyperplane. -/
theorem multiplier_annihilates {ι : Type} (X : ι → End ℂ V)
    (hs : ∀ i, ∃ j, ∀ v, L (X i v) = X i (L v) + X j v)
    (he : ∀ i v, e (X i v) = 0) (f : ℂ → ℂˣ) (i : ι) (v : V) :
    e (h.multiplier f (X i v)) = 0 := by
  let A := ⨆ i, LinearMap.range (X i)
  have hm (i : ι) (v : V) : X i v ∈ A :=
    (le_iSup (fun i ↦ LinearMap.range (X i)) i) (LinearMap.mem_range_self _ _)
  have ha : A ≤ A.comap L := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨j, hj⟩ := hs i
    change L (X i w) ∈ A
    rw [hj]
    exact A.add_mem (hm _ _) (hm _ _)
  have hk : A ≤ LinearMap.ker e := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨w, rfl⟩
    exact he i w
  exact hk (h.multiplier_mem f A ha _ (hm i v))

end ClassicalFPP.OrdinaryInduction.Angular
