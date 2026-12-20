import ClassicalFPP.SectionFourOriginalParabolicGeometry
import ClassicalFPP.RootGradingTransportComplex

/-! The original positive radical is stable under the Cartan involution. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "t" => originalNativeFullCartan n

/-- The actual positive radical of the original graded parabolic is
preserved by the original Cartan involution. -/
theorem originalGradedRadical_theta_stable (c : Fin n → ℝ) (X : g) :
    (P).theta.toLinearMap.baseChange ℂ X ∈ originalGradedRadical n c ↔
      X ∈ originalGradedRadical n c := by
  let f := complexificationLieEquiv (P).theta
  have hmap : (t).map f.toLieHom = t := by
    ext Y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      change (P).theta.toLinearMap.baseChange ℂ Z ∈ t
      rw [originalNativeFullCartan_theta_fixed n ⟨Z, hZ⟩]
      exact hZ
    · intro hY
      refine ⟨Y, hY, ?_⟩
      change (P).theta.toLinearMap.baseChange ℂ Y = Y
      exact originalNativeFullCartan_theta_fixed n ⟨Y, hY⟩
  have hparameter :
      (f.ofSubalgebras t t hmap) (originalNativeFullCartanParameter n c) =
        originalNativeFullCartanParameter n c := by
    apply Subtype.ext
    change (P).theta.toLinearMap.baseChange ℂ
      (originalNativeFullCartanParameter n c).val =
        (originalNativeFullCartanParameter n c).val
    exact originalNativeFullCartan_theta_fixed n _
  have h := positiveRootSubalgebra_comap_of_complex_lieEquiv f t t hmap
    (originalNativeFullCartanParameter n c)
  rw [hparameter] at h
  change f X ∈ positiveRootSubalgebra t (originalNativeFullCartanParameter n c) ↔
    X ∈ positiveRootSubalgebra t (originalNativeFullCartanParameter n c)
  constructor
  · intro hX
    have hX' : X ∈ (positiveRootSubalgebra t
        (originalNativeFullCartanParameter n c)).comap f.toLieHom := hX
    rwa [← h] at hX'
  · intro hX
    have hX' : X ∈ (positiveRootSubalgebra t
        (originalNativeFullCartanParameter n c)).comap f.toLieHom := by
      rw [← h]
      exact hX
    exact hX'

end ClassicalFPP.SectionFour
