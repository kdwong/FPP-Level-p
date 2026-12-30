import AlgebraicFPP.SpinCompactProduct
import Mathlib.Data.List.Induction

/-! Realization of the paired signs by actual coordinate plane rotations. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}


private theorem minus_pi_rotation {i j : Fin n} (hij : i ≠ j) :
    (coordinatePlane hij (Multiplicative.ofAdd (-Real.pi)) : CliffordAlgebra (realForm (Fin n))) =
      ι (realForm (Fin n)) (Pi.basisFun ℝ _ i) * ι (realForm (Fin n)) (Pi.basisFun ℝ _ j) := by
  rw [coordinatePlane_formula hij (-Real.pi)]
  simp [neg_div,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem signLift_of_rotations (L : Subgroup (compactSpin (Fin n)))
    (hL : ∀ (i j : Fin n) (hij : i ≠ j) (t : ℝ),
      coordinatePlane hij (Multiplicative.ofAdd t) ∈ L)
    (e : Fin c ↪ Fin n) (s : Signs c) : signLift e s ∈ L := by
  let f := fun i ↦ Pi.basisFun ℝ (Fin n) (e i)
  let op := ι (realForm (Fin n))
  have step (l : List (Fin c)) (hn : l.Nodup) (he : Even l.length) :
      ∃ g ∈ L, g.val = ((l.map f).map op).prod := by
    induction l using List.twoStepInduction with
    | nil => exact ⟨1,L.one_mem,by simp⟩
    | singleton i => simp at he
    | cons_cons i j l ih _ =>
      have hij : i ≠ j := fun h ↦ (List.nodup_cons.mp hn).1 (by simp [h])
      have hl : Even l.length := by
        obtain ⟨r,hr⟩ := he
        simp only [List.length_cons] at hr
        exact ⟨r-1,by omega⟩
      obtain ⟨g,hg,hg'⟩ := ih hn.of_cons.of_cons hl
      have h : e i ≠ e j := fun he ↦ hij (e.injective he)
      refine ⟨_,L.mul_mem (hL _ _ h (-Real.pi)) hg,?_⟩
      change (coordinatePlane h (Multiplicative.ofAdd (-Real.pi))).val * g.val = _
      rw [minus_pi_rotation,hg']
      simp only [List.map_cons,List.prod_cons,mul_assoc]
      rfl
  have hn : (order c).Nodup := nodup_exteriorIndexList (Finset.univ : Finset (Fin c))
  obtain ⟨g,hg,he⟩ := step (minusWord s (order c)) (hn.filter _) (minusWord_even s)
  rwa [← (show g = signLift e s from Subtype.ext he)]

/-- The coordinate planes in the two spin factors. -/
abbrev SpinPlanes (n c : ℕ) :=
  {ij : Fin n × Fin n // ij.1 ≠ ij.2} ⊕ {ij : Fin c × Fin c // ij.1 ≠ ij.2}

def spinRotation (r : SpinPlanes n c) (t : ℝ) : spinProduct n c :=
  match r with
  | .inl p => (coordinatePlane p.property (Multiplicative.ofAdd t),1)
  | .inr p => (1,coordinatePlane p.property (Multiplicative.ofAdd t))

theorem pairedSigns_of_rotations (L : Subgroup (spinProduct n c))
    (h : ∀ r t, spinRotation r t ∈ L) (e : Fin c ↪ Fin n) (s : Signs c) :
    pairedSigns e s ∈ L := by
  have h₁ : (signLift e s,1) ∈ L :=
    signLift_of_rotations (L.comap (MonoidHom.inl (compactSpin (Fin n)) (compactSpin (Fin c))))
      (fun i j hij t ↦ h (.inl ⟨(i,j),hij⟩) t) e s
  have h₂ : (1,signLift (Function.Embedding.refl _) s) ∈ L :=
    signLift_of_rotations (L.comap (MonoidHom.inr (compactSpin (Fin n)) (compactSpin (Fin c))))
      (fun i j hij t ↦ h (.inr ⟨(i,j),hij⟩) t) (Function.Embedding.refl _) s
  simpa [pairedSigns] using L.mul_mem h₁ h₂

end ClassicalFPP.SectionSeven.Axes
