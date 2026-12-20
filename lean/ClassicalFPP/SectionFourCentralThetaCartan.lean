import ClassicalFPP.SectionFourCentralLeviCartan

/-! Stability of the common central Cartan under the original involution. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private abbrev centralTheta :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))

/-- The chosen regular split element is in the negative eigenspace of
the original real Cartan involution. -/
theorem centralRegularRealSplit_theta :
    (originalSymplecticCartanPair n).theta (centralRegularRealSplit s hs) =
      -(centralRegularRealSplit s hs) := by
  apply Subtype.ext
  change -((centralRegularRealSplit s hs).val.transpose) =
    -(centralRegularRealSplit s hs).val
  rw [centralRegularRealSplit, centralRealSplitLinear_transpose]

theorem centralTheta_involutive : Function.Involutive (centralTheta (n := n)) := by
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [centralTheta, complexificationLieEquiv_tmul,
        symplecticNegativeTranspose_involutive n x]
  | add x y hx hy => simpa only [map_add, hx, hy]

theorem centralCommonCartan_theta_mem {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hX : X ∈ centralCommonCartan s hs) :
    centralTheta X ∈ centralCommonCartan s hs := by
  let H := centralRegularComplexSplit s hs
  let K := originalNativeParameterElement n (fun i ↦ signedContent mu i)
  have h := (central_joint_centralizer_iff_commonCartan s hs mu hlen hform X).mpr hX
  have hH : centralTheta H = -H := centralRealSplit_theta s hs _
  have hK : centralTheta K = K := centralParameter_theta (n := n) _
  have hH' : ⁅centralTheta H, centralTheta X⁆ = 0 := by
    rw [← (centralTheta (n := n)).map_lie, h.1, map_zero]
  have hK' : ⁅centralTheta K, centralTheta X⁆ = 0 := by
    rw [← (centralTheta (n := n)).map_lie, h.2, map_zero]
  rw [hH, neg_lie] at hH'
  rw [hK] at hK'
  apply (central_joint_centralizer_iff_commonCartan s hs mu hlen hform _).mp
  exact ⟨neg_eq_zero.mp hH', hK'⟩

theorem centralCommonCartan_theta_map {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (centralCommonCartan s hs).map (centralTheta (n := n)) =
      centralCommonCartan s hs := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact centralCommonCartan_theta_mem s hs mu hlen hform Y hY
  · intro hX
    refine ⟨centralTheta X, centralCommonCartan_theta_mem s hs mu hlen hform X hX, ?_⟩
    exact centralTheta_involutive X

/-- The original Cartan involution restricts to an involution of the
actual common Cartan attached to the central normal form. -/
def centralCommonCartan_theta {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (centralCommonCartan s hs) ≃ₗ⁅ℂ⁆ (centralCommonCartan s hs) :=
  (centralTheta (n := n)).ofSubalgebras _ _
    (centralCommonCartan_theta_map s hs mu hlen hform)

theorem centralCommonCartan_theta_include {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (X : centralCommonCartan s hs) :
    ((centralCommonCartan_theta s hs mu hlen hform X : centralCommonCartan s hs) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
        centralTheta X.val := by
  rfl

theorem centralCommonCartan_theta_involutive {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    Function.Involutive (centralCommonCartan_theta s hs mu hlen hform) := by
  intro X
  apply Subtype.ext
  rw [centralCommonCartan_theta_include, centralCommonCartan_theta_include]
  exact centralTheta_involutive X.val

end ClassicalFPP.SectionFour
