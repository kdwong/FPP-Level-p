import ClassicalFPP.SectionFiveQuaternionicRealWeights

/-! Real coordinates and squared distances for the actual compact weight form. -/

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "b" => originalQuaternionicCompactCartanBasis p q
local notation "E" => originalQuaternionicCartanEquiv p q
local notation "W" => originalQuaternionicCoordinateWeight p q
local notation "ψ" => originalQuaternionicCompactWeightCoordinates p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

attribute [local irreducible] originalQuaternionicCoordinateWeight
  originalQuaternionicCompactCartanBasis originalQuaternionicCartanEquiv

/-- Every weight real on the imaginary compact-real Cartan has real coordinates. -/
theorem originalQuaternionicCompactWeight_exists_real_coordinates
    (μ : Module.Dual ℂ T)
    (hμ : ∀ Z : T, ∀ Y : (P).kReal,
      (((Z : T).val : (P).k) : G) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ Z).im = 0) :
    ∃ a : Idx → ℝ, W (fun i ↦ (a i : ℂ)) = μ := by
  refine ⟨fun i ↦ (ψ μ i).re, originalQuaternionicCompactWeightCoordinates_injective p q ?_⟩
  apply (originalQuaternionicCoordinateWeight_coordinates p q _).trans
  funext i
  apply Complex.ext
  · rfl
  · exact (originalQuaternionicCompactWeightCoordinates_real p q μ hμ i).symm

/-- The actual compact quadratic form is Euclidean squared distance in real coordinates. -/
theorem originalQuaternionicCoordinateForm_sq_dist (a d : Idx → ℝ) :
    originalQuaternionicCompactCoordinateForm p q
      (W (fun i ↦ (a i : ℂ)) - W (fun i ↦ (d i : ℂ)))
      (W (fun i ↦ (a i : ℂ)) - W (fun i ↦ (d i : ℂ))) =
        ∑ i : Idx, (a i - d i) ^ 2 := by
  have hc : ψ (W (fun i ↦ (a i : ℂ)) - W (fun i ↦ (d i : ℂ))) =
      (fun i ↦ (a i : ℂ)) - (fun i ↦ (d i : ℂ)) :=
    ((ψ).map_sub _ _).trans (congrArg₂ (· - ·)
      (originalQuaternionicCoordinateWeight_coordinates p q _)
      (originalQuaternionicCoordinateWeight_coordinates p q _))
  calc
    _ = (star (ψ (W (fun i ↦ (a i : ℂ)) - W (fun i ↦ (d i : ℂ)))) ⬝ᵥ
        ψ (W (fun i ↦ (a i : ℂ)) - W (fun i ↦ (d i : ℂ)))).re :=
      originalQuaternionicCompactCoordinateForm_apply p q _ _
    _ = (star ((fun i ↦ (a i : ℂ)) - (fun i ↦ (d i : ℂ))) ⬝ᵥ
        ((fun i ↦ (a i : ℂ)) - (fun i ↦ (d i : ℂ)))).re :=
      congrArg (fun z : Idx → ℂ ↦ (star z ⬝ᵥ z).re) hc
    _ = _ := by
      simp [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, pow_two]

/-- Restriction of a full coordinate sum agrees with the corresponding compact coordinate weight. -/
theorem originalQuaternionicCoordinateWeight_full_sum {n : ℕ}
    (e : Fin n ≃ Idx) (a : Fin n → ℂ) :
    (∑ i : Fin n, a i • originalQuaternionicFullWeightBasis p q (e i)).comp
        (E).toLinearMap = W (fun k ↦ a (e.symm k)) := by
  classical
  apply (b).ext
  intro k
  have hw : W (fun k ↦ a (e.symm k)) (b k) = a (e.symm k) :=
    congrFun (originalQuaternionicCoordinateWeight_coordinates p q _) k
  apply Eq.trans ?_ hw.symm
  change (∑ i : Fin n, a i • originalQuaternionicFullWeightBasis p q (e i))
    ((E) (b k)) = a (e.symm k)
  have hd (i : Fin n) : originalQuaternionicFullWeightBasis p q (e i)
      ((E) (b k)) = if k = e i then 1 else 0 :=
    Basis.dualBasis_apply_self ((b).map (E).toLinearEquiv) (e i) k
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Eq.trans (Finset.sum_congr rfl (fun i _ ↦ congrArg (a i * ·) (hd i)))
  simp only [mul_ite, mul_one, mul_zero]
  refine (Finset.sum_eq_single (e.symm k) ?_ ?_).trans ?_
  · intro j _ hj
    have hkj : k ≠ e j := by
      intro h
      exact hj ((congrArg e.symm h).trans (e.symm_apply_apply j)).symm
    exact if_neg hkj
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · simp only [e.apply_symm_apply, if_true]

end ClassicalFPP.SectionFive
