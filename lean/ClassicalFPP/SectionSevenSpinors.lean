import ClassicalFPP.SpinClifford
import Mathlib.Tactic.Module

/-! The two isotropic Clifford operators on an oriented real plane.
We omit the common factor 1/√2. Interchanging the two orientations
replaces θ = i by θ = -i. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven

variable {I : Type} [Fintype I] {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

def isotropic (i j : I) (θ : ℂ) : Module.End ℂ X :=
  coordinate F i + θ • coordinate F j

variable {i j : I} {θ : ℂ} {s : X}

theorem coordinate_anti {i j : I} (h : i ≠ j) (s : X) :
    coordinate F i (coordinate F j s) = -coordinate F j (coordinate F i s) :=
  LinearMap.congr_fun (coordinate_anticommute F h) s

theorem isotropic_sq (h : i ≠ j) (hθ : θ * θ = -1) (s : X) :
    isotropic F i j θ (isotropic F i j θ s) = 0 := by
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    coordinate_square_apply, coordinate_anti F h, smul_add, smul_smul, hθ]
  simp only [neg_smul, one_smul, smul_neg]
  abel

theorem isotropic_exists [Nontrivial X] (h : i ≠ j) (hθ : θ * θ = -1) :
    ∃ s : X, s ≠ 0 ∧ isotropic F i j θ s = 0 := by
  obtain ⟨s, hs⟩ := exists_ne (0 : X)
  by_cases hz : isotropic F i j θ s = 0
  · exact ⟨s, hs, hz⟩
  exact ⟨_, hz, isotropic_sq F h hθ s⟩

theorem isotropic_complement (hz : isotropic F i j θ s = 0) :
    isotropic F i j (-θ) s = (2 : ℂ) • coordinate F i s := by
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply] at hz ⊢
  rw [eq_neg_of_add_eq_zero_right hz, neg_neg, two_smul]

theorem isotropic_ne (hs : s ≠ 0) (hz : isotropic F i j θ s = 0) :
    isotropic F i j (-θ) s ≠ 0 := by
  rw [isotropic_complement F hz]
  apply smul_ne_zero (by norm_num)
  intro h
  have := coordinate_square_apply F i s
  rw [h, map_zero] at this
  exact hs (neg_eq_zero.mp this.symm)

theorem isotropic_pair (h : i ≠ j) (hz : isotropic F i j θ s = 0) :
    isotropic F i j θ (isotropic F i j (-θ) s) = (-4 : ℂ) • s := by
  rw [isotropic_complement F hz, map_smul]
  have hci := congrArg (coordinate F i) hz
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    map_zero, coordinate_square_apply, coordinate_anti F h, smul_neg] at hci
  have he : θ • coordinate F j (coordinate F i s) = -s := by
    exact neg_injective ((eq_neg_of_add_eq_zero_right hci).trans (by rw [neg_neg]))
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, coordinate_square_apply, he]
  module

theorem isotropic_orthogonal {k l : I} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (θ δ : ℂ) (s : X) :
    isotropic F i j θ (isotropic F k l δ s) = -isotropic F k l δ (isotropic F i j θ s) := by
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    coordinate_anti F hik, coordinate_anti F hil, coordinate_anti F hjk, coordinate_anti F hjl]
  module

/-- The infinitesimal rotation sends the first real vector to the second. -/
def planeJ (i j : I) : Module.End ℂ X := -rotation F i j

theorem planeJ_source (hθ : θ * θ = -1) (hz : isotropic F i j θ s = 0) :
    planeJ F i j s = (-θ / 2) • s := by
  have h := congrArg (fun x : X ↦ θ • x) hz
  simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    hθ, neg_smul, one_smul, smul_zero] at h
  have eq : coordinate F j s = θ • coordinate F i s := (sub_eq_zero.mp
    (show θ • coordinate F i s - coordinate F j s = 0 by rwa [sub_eq_add_neg])).symm
  simp only [planeJ, rotation, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.mul_apply,
    eq, map_smul, coordinate_square_apply]
  module

theorem planeJ_target (h : i ≠ j) (hθ : θ * θ = -1) (s : X) :
    planeJ F i j (isotropic F i j (-θ) s) = (θ / 2) • isotropic F i j (-θ) s := by
  have eq := isotropic_sq F h (show -θ * -θ = -1 by rw [neg_mul_neg, hθ]) s
  simpa only [neg_neg] using planeJ_source F (show -θ * -θ = -1 by rw [neg_mul_neg, hθ]) eq

end ClassicalFPP.SectionSeven
