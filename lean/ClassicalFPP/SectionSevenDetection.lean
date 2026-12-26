import ClassicalFPP.SectionSevenSpinors
import ClassicalFPP.SpinFullTransition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The first-order terms at the identity of the two spin deformations. -/

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SpinClifford Module
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven

variable {X X' Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y] [Module ℂ Y]
    {c r : ℕ}

/-- A coordinate of the Clifford contraction of the moving lines. -/
theorem line_detection {I : Finset (Fin c)} (hI : I.Nonempty)
    (C : Fin c → X ≃ₗ[ℂ] X') {w : X ⊗[ℂ] Y} (hw : w ≠ 0) :
    (∑ i ∈ I, (Pi.basisFun ℂ (Fin c) i ⊗ₜ[ℂ] (C i).rTensor Y w)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hI
  let P := (TensorProduct.lid ℂ (X' ⊗[ℂ] Y)).toLinearMap.comp
    ((LinearMap.proj i : (Fin c → ℂ) →ₗ[ℂ] ℂ).rTensor (X' ⊗[ℂ] Y))
  intro hz
  have he := congrArg P hz
  simp [P, Pi.basisFun_apply, Pi.single_apply, hi, eq_comm] at he
  exact hw (((C i).rTensor Y).injective (by rw [map_zero, he]))

variable {A : Type} [Fintype A] (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X)

theorem full_detection {I : Finset (Fin c)} (hI : I.Nonempty)
    (e : Fin c ↪ A) {w : X ⊗[ℂ] Y} (hw : w ≠ 0) :
    (∑ i ∈ I, (Pi.basisFun ℂ (Fin c) i ⊗ₜ[ℂ] (coordinate F (e i)).rTensor Y w)) ≠ 0 :=
  line_detection hI (fun i ↦ LinearEquiv.ofBijective _ (coordinate_bijective F (e i))) hw

theorem half_detection [LinearOrder A] {I : Finset (Fin c)} (hI : I.Nonempty)
    (e : Fin c ↪ A) (he : Even (Fintype.card A)) (ε : ℂ)
    {w : chirality F ε ⊗[ℂ] Y} (hw : w ≠ 0) :
    (∑ i ∈ I, (Pi.basisFun ℂ (Fin c) i ⊗ₜ[ℂ]
      (halfMultiplication F he ε (e i)).rTensor Y w)) ≠ 0 :=
  line_detection hI (fun i ↦ halfMultiplicationEquiv F he ε (e i)) hw

/-- A family of disjoint oriented pairs of axes. -/
abbrev PairedAxes (r : ℕ) (A : Type) := (Fin r × Bool) ↪ A

variable (e : PairedAxes r A)

def planeOp (θ : ℂ) (i : Fin r) : End ℂ X := isotropic F (e (i,false)) (e (i,true)) θ

theorem plane_pair {θ : ℂ} {i : Fin r} {s : X} (h : planeOp F e θ i s = 0) :
    planeOp F e θ i (planeOp F e (-θ) i s) = (-4 : ℂ) • s :=
  isotropic_pair F (by simp [e.injective.eq_iff]) h

theorem plane_orthogonal {θ : ℂ} {i j : Fin r} (hij : i ≠ j) {s : X}
    (h : planeOp F e θ i s = 0) (δ : ℂ) : planeOp F e θ i (planeOp F e δ j s) = 0 := by
  unfold planeOp at *
  rw [isotropic_orthogonal F (by simp [e.injective.eq_iff, hij])
    (by simp [e.injective.eq_iff, hij]) (by simp [e.injective.eq_iff, hij])
    (by simp [e.injective.eq_iff, hij]), h, map_zero, neg_zero]

/-- Clifford multiplication by the opposite isotropic vector in the
selected plane kills every other summand. No independence assertion
about the projections to the raised even representation is needed. -/
theorem plane_detection {θ : ℂ} {I : Finset (Fin r)} {j : Fin r} (hj : j ∈ I)
    {s : X} (hs : s ≠ 0) (h : planeOp F e θ j s = 0)
    (a : Fin r → Y) (ha : a j ≠ 0) :
    (∑ i ∈ I, a i ⊗ₜ[ℂ] planeOp F e (-θ) i s) ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ ha
  let P := (TensorProduct.lid ℂ X).toLinearMap.comp
    (TensorProduct.map f (planeOp F e θ j))
  intro hz
  have he := congrArg P hz
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj] at he
  · simp [P, plane_pair F e h, hf] at he
    exact hs he
  intro i _ hi
  simp [P, plane_orthogonal F e (Ne.symm hi) h]

end ClassicalFPP.SectionSeven
