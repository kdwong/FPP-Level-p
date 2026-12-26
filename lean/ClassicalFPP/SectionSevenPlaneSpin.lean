import ClassicalFPP.SectionSevenPolarization
import ClassicalFPP.SectionSevenSpinDimensions

/-! Multiplicity of simultaneous half-spin weights and decomposition
of a nonzero linear coefficient into its rotation components. -/

noncomputable section
open scoped Classical
open Module ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSeven

variable {A : Type} [Fintype A] {X : Type*} [AddCommGroup X] [Module ℂ X] {r : ℕ}
    (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X) (e : PairedAxes r A)

namespace polarization

theorem dimension [FiniteDimensional ℂ X] (θ : Fin r → ℂ) (hθ : ∀ i, θ i * θ i = -1)
    (P : Finset (Fin r)) :
    finrank ℂ (polarization F e θ P) * 2 ^ P.card = finrank ℂ X := by
  induction P using Finset.induction_on with
  | empty =>
    have he : polarization F e θ ∅ = ⊤ := by
      apply top_unique
      intro s _ i hi
      simp at hi
    rw [he, finrank_top, Finset.card_empty, pow_zero, mul_one]
  | @insert i P hi ih =>
    have he := Submodule.finrank_sup_add_finrank_inf_eq
      (part F e θ P i (θ i)) (part F e θ P i (-θ i))
    rw [sum hi (hθ i), (disjoint (θ i)).eq_bot, finrank_bot, add_zero,
      ← (switch (F := F) (e := e) (θ := θ) hi (θ i)).finrank_eq] at he
    rw [extra, Finset.card_insert_of_notMem hi, pow_succ', ← mul_assoc, mul_two, ← he, ih]

theorem residual_dimension {m : ℕ} (hA : Fintype.card A = 2*(r+m)+1)
    (G : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ (standardSpace A))
    (θ : Fin r → ℂ) (hθ : ∀ i, θ i * θ i = -1) :
    finrank ℂ (polarization G e θ Finset.univ) = 2 ^ m := by
  let _ : Module.Finite ℂ (standardSpace A) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card A / 2))).ExteriorAlgebra
  have hh := dimension G e θ hθ Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, exterior_finrank,
    show 2 ^ (Fintype.card A / 2) = (2 : ℕ) ^ m * 2 ^ r by
      rw [← pow_add, show Fintype.card A / 2 = m + r by omega]] at hh
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hh

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- Components for simultaneous rotations with arbitrary orientation. -/
theorem component (θ : ℂ) (hθ : θ * θ = -1) (T : X →ₗ[ℂ] Y)
    {x : X} (hx : T x ≠ 0) (P : Finset (Fin r)) :
    ∃ (a : Fin r → ℤ) (s : X), (∀ i, |a i| = 1) ∧
      s ∈ polarization F e (fun i ↦ (a i : ℂ) * θ) P ∧ T s ≠ 0 := by
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1,x,by simp,fun i hi ↦ by simp at hi,hx⟩
  | @insert i P hi ih =>
    obtain ⟨a, s, ha, hs, hn⟩ := ih
    let u := fun j ↦ (a j : ℂ) * θ
    have h : s ∈ part F e u P i θ ⊔ part F e u P i (-θ) := by rw [sum hi hθ]; exact hs
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have extend (b : ℤ) (hb : |b| = 1) (w : X) (hw : w ∈ part F e u P i ((b : ℂ) * θ))
        (hne : T w ≠ 0) : ∃ (a : Fin r → ℤ) (s : X), (∀ j, |a j| = 1) ∧
          s ∈ polarization F e (fun j ↦ (a j : ℂ) * θ) (insert i P) ∧ T s ≠ 0 := by
      refine ⟨Function.update a i b,w,fun j ↦ ?_,?_,hne⟩
      · by_cases h : j = i <;> simp [h, hb, ha]
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hmem
      · subst j
        simpa using (show planeOp F e ((b : ℂ)*θ) i w = 0 from hw.2)
      have hji : j ≠ i := by rintro rfl; contradiction
      simpa only [Function.update_of_ne hji, u] using hw.1 j hmem
    by_cases h : T y = 0
    · exact extend (-1) (by simp) z (by simpa using hz) (by simpa [h] using hn)
    exact extend 1 (by simp) y (by simpa using hy) h

end polarization
end ClassicalFPP.SectionSeven
