import ClassicalFPP.SectionEightPlaneCentralizer

/-! Linear coordinates on the space of area forms. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {r δ : ℕ}
local notation "I" => Index r δ

def areaEmbedding (δ : ℕ) : (Fin r → ℂ) →ₗ[ℂ] alternating (Index r δ) where
  toFun := areaTensor δ
  map_add' y z := by
    apply Subtype.ext
    change areas δ (y + z) = areas δ y + areas δ z
    ext a b
    rcases a with ⟨i,k⟩|i <;> rcases b with ⟨j,l⟩|j <;> simp [areas,blockDiagonal_apply]
    split <;> simp [add_mul]
  map_smul' c y := by
    apply Subtype.ext
    change areas δ (c • y) = c • areas δ y
    ext a b
    rcases a with ⟨i,k⟩|i <;> rcases b with ⟨j,l⟩|j <;> simp [areas,blockDiagonal_apply]
    split <;> simp [mul_assoc]

def areaDual (δ : ℕ) :
    (Fin r → ℂ) →ₗ[ℂ] Module.Dual ℂ (alternating (Index r δ)) :=
  (pairing _).comp (areaEmbedding δ)

theorem areaDual_plane (y : Fin r → ℂ) (i : Fin r) :
    areaDual δ y (basic (axis i 0) (axis i 1)) = y i := pairing_plane y i

theorem areaDual_injective (r δ : ℕ) : Function.Injective (areaDual (r := r) δ) := by
  intro y z h
  funext i
  rw [← areaDual_plane (δ := δ) y i,h,areaDual_plane]

theorem areaEmbedding_single (i : Fin r) :
    areaEmbedding δ (Pi.single i 1) = basic (axis i 0) (axis i 1) := by
  apply Subtype.ext
  change areas δ (Pi.single i 1) = _
  rw [← plane_matrix]
  congr 1
  ext j
  by_cases hj : j = i <;> simp [Pi.single_apply,hj]

theorem invariant_areaDual {K : Type*} (hδ : δ ≤ 1) (ρ : K → Matrix I I ℂ)
    (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U)
    (y : Fin r → ℂ) (k : K) (X : alternating I) :
    areaDual δ y (wedge (ρ k) X) = areaDual δ y X := by
  apply (centralizer_dual_iff hδ ρ hρ (areaDual δ y)).mpr _ k X
  exact ⟨y,rfl,fun z h ↦ (areaDual_injective r δ h).symm⟩

/-- The coordinate pairing of area forms is the ordinary dot product,
with no factor of two. -/
theorem areaDual_embedding (y z : Fin r → ℂ) :
    areaDual δ y (areaEmbedding δ z) = ∑ i, z i * y i := by
  have he : z = ∑ i, z i • (Pi.single i 1 : Fin r → ℂ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,areaEmbedding_single,areaDual_plane,smul_eq_mul]

end ClassicalFPP.SectionEight.Areas
