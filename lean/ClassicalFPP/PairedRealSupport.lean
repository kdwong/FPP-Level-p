import ClassicalFPP.PairedAxisSupport
import ClassicalFPP.RetainedLieResults

/-! Complex conjugation of a summand of the split matrix realization. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "R" => orthogonalPairingRootVector o ho
local notation "E" i:arg j:arg => (Matrix.single i j (1 : ℂ) : Matrix J J ℂ)

open scoped ComplexConjugate
variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  {s : Set J} (hs : ∀ i, o i ∈ s ↔ i ∈ s)
  (hn : ∀ i ∈ s, o i ≠ i)
  (hσ : ∀ i ∈ s, complexificationConjugation g (φ.symm (orthogonalPairingRootVector o ho i i)) =
    -φ.symm (orthogonalPairingRootVector o ho i i))

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "σ" => complexificationConjugation g

include hσ in
theorem axis_conjugate {i : J} (hi : i ∈ s) (X : L) (c : ℂ)
    (h : ⁅R i i,X⁆ = c • X) :
    ⁅R i i,φ (σ (φ.symm X))⁆ = -conj c • φ (σ (φ.symm X)) := by
  have he := congrArg (fun Y : L ↦ φ (σ (φ.symm Y))) h
  have hn (a b : ℂ ⊗[ℝ] g) : ⁅-a,b⁆ = -⁅a,b⁆ := neg_lie a b
  rw [φ.symm.map_lie,(σ).map_lie,hσ i hi,hn,map_neg,φ.map_lie,φ.apply_symm_apply,
    map_smul,complexificationConjugation_smul,map_smul] at he
  rw [neg_smul,← he,neg_neg]

include hs hn hσ in
theorem paired_unit_real {i j : J} (hi : i ∈ s) (hj : j ∈ s) :
    Supported s (φ (σ (φ.symm (R i j)))).val := by
  by_cases he : i = j
  · subst j
    rw [hσ i hi,map_neg,φ.apply_symm_apply]
    change Supported s (-(R i i).val)
    simpa only [neg_one_smul] using (paired_supported o ho hs hi hi).smul (-1)
  by_cases h : i = o j
  · rw [h,orthogonalPairingRootVector_opp_right_eq_zero,map_zero,map_zero,map_zero]
    exact Supported.zero s
  have h' : j ≠ o i := fun e ↦ h (by rw [e,ho])
  apply paired_support_of_axes o ho hs hi hj he h
  · have he₁ : ⁅R i i,R i j⁆ = (1:ℂ) • R i j := by
      rw [axis_lie]
      simp [axis,(hn i hi).symm,Ne.symm he,h']
    simpa only [map_one] using axis_conjugate o ho φ hσ hi _ _ he₁
  have he₂ : ⁅R j j,R i j⁆ = (-1:ℂ) • R i j := by
    rw [axis_lie]
    simp [axis,(hn j hj).symm,he,h]
  simpa only [map_neg,map_one,neg_neg] using axis_conjugate o ho φ hσ hj _ _ he₂

include hs hn hσ in
/-- The real form preserves the supported summand if all of its
coordinate axes are imaginary. -/
theorem paired_real (X : ℂ ⊗[ℝ] g) (hx : Supported s (φ X).val) :
    Supported s (φ (σ X)).val := by
  let f : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix J J ℂ := (L).incl.comp φ.toLieHom
  change Supported s (f (σ X))
  have h : X = φ.symm ((2:ℂ)⁻¹ • ∑ i, ∑ j, (φ X).val i j • R i j) :=
    (φ.symm_apply_apply X).symm.trans
      (congrArg φ.symm (orthogonalPairing_eq_sum_rootVectors o ho (φ X)))
  rw [h]
  simp only [map_smul,map_sum,complexificationConjugation_smul]
  apply Supported.smul
  apply Supported.sum
  intro i _
  apply Supported.sum
  intro j _
  by_cases he : (φ X).val i j = 0
  · rw [he,map_zero,zero_smul]
    exact Supported.zero s
  apply Supported.smul
  exact paired_unit_real o ho φ hs hn hσ (hx i j he).1 (hx i j he).2

end ClassicalFPP.CompactFactor
