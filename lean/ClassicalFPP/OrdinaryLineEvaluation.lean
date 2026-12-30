import ClassicalFPP.OrdinaryInductionEvaluation

/-! Evaluation for a family induced from a line with varying exponent. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : Representations.{u} L) (b : Z.V ≃ₗ[ℂ] ℂ)
local notation "Q" => N.parabolicData.parabolic

/-- Scalar of the fixed inducing line, including the half-density. -/
def fixedExponent (X : Q) : ℂ :=
  b (Z.action (N.parabolicData.projection X) (b.symm 1)) + N.halfDensity.differential X

variable (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "M" => CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z
local notation "e" => N.parameterEvaluation hP χ Z

theorem parameter_line (Y : Q) (v : (M).V) :
    b ((e) ((M).action Y.val v)) =
      (N.fixedExponent Z b Y + χ.differential Y) * b ((e) v) := by
  have hz (w : Z.V) : b (Z.action (N.parabolicData.projection Y) w) =
      b (Z.action (N.parabolicData.projection Y) (b.symm 1)) * b w := by
    have hw : w = b w • b.symm 1 := by
      apply b.injective
      rw [map_smul,b.apply_symm_apply,smul_eq_mul,mul_one]
    conv => lhs; rw [hw]
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rw [N.parameterEvaluation_action,map_add,hz,map_smul,smul_eq_mul,fixedExponent,add_assoc,
    ← add_mul]

variable {ι Ξ : Type*} (K : LieSubalgebra ℂ g)
  (hspan : ((N.parabolicData.parabolic)).toSubmodule ⊔ K.toSubmodule = ⊤)
  (X : ι → g)

include hspan in
theorem split_for_evaluation :
    ∃ Y : ι → K, ∀ i, X i - (Y i).val ∈ Q := by
  have h (i : ι) : ∃ Y : K, X i - Y.val ∈ Q := by
    have hm : X i ∈ (Q).toSubmodule ⊔ K.toSubmodule := by rw [hspan]; trivial
    obtain ⟨U,hU,V,hV,he⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨V,hV⟩,?_⟩
    change X i - V ∈ Q
    rw [← he,add_sub_cancel_right]
    exact hU
  exact Classical.axiomOfChoice h

/-- For any splitting along the compact subalgebra, the dependence of
the evaluated differential on the twisting character is affine. -/
theorem parameter_line_family
    (Y : ι → K) (hY : ∀ i, X i - (Y i).val ∈ Q)
    (w : ι → ℂ) (ξ : Ξ → PairCharacter N.parabolicData.parabolicPair)
    (d : Ξ → g →ₗ[ℂ] ℂ) (hd : ∀ x U, (ξ x).differential U = d x U.val)
    (hk : ∀ x (U : K), d x U.val = 0) :
    ∃ c : ι → ℂ, ∀ x i,
      let S := (N.parameterFunctor (ξ x) hP).obj Z
      let f := b.toLinearMap.comp (N.parameterEvaluation hP (ξ x) Z)
      ∀ v : S.V, f (S.action (X i - (Y i).val) v) =
        (c i - w i + d x (X i)) * f v := by
  refine ⟨fun i ↦ N.fixedExponent Z b ⟨_,hY i⟩ + w i,fun x i ↦ ?_⟩
  intro S f v
  have h := N.parameter_line hP Z b (ξ x) ⟨_,hY i⟩ v
  rw [hd,show (⟨_,hY i⟩ : Q).val = X i - (Y i).val from rfl,map_sub (d x),hk,sub_zero] at h
  rw [add_sub_cancel_right]
  exact h

end ClassicalFPP.OrdinaryInduction.NormalizedData
