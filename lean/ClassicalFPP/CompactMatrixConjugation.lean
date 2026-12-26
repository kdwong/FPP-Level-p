import ClassicalFPP.CompactHermitian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Topology
open scoped Matrix.Norms.Elementwise

namespace ClassicalFPP

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

local notation "M" => Matrix n n ℂ
local notation "G" => Matrix.GeneralLinearGroup n ℂ

private theorem matrix_conjugation_single_apply (A B : M) (i j a b : n) :
    ((A * Matrix.single i j 1 * B : M) a b) = A a i * B j b := by
  classical
  rw [mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro a _ ha
    rw [Matrix.single_mul_apply_of_ne (1 : ℂ) i j a b ha B, mul_zero]
  · simp

/-- A uniform entry bound on the conjugates of the matrix units, together
with unit determinant modulus, bounds the matrices themselves. -/
theorem matrix_norm_le_of_bounded_conjugation
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g : G,
      ‖(g : M).det‖ = 1 →
      (∀ i j, ‖(g : M) * Matrix.single i j 1 * (↑g⁻¹ : M)‖ ≤ r) →
      ‖(g : M)‖ ≤ c := by
  let S := Matrix.det '' Metric.closedBall (0 : M) r
  have hS : IsCompact S := (isCompact_closedBall _ _).image continuous_id.matrix_det
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hS.isBounded
  refine ⟨max 1 b, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro g hdet hconj
  have hinv : ‖(↑g⁻¹ : M).det‖ = 1 := by
    have h : ‖(g : M).det‖ * ‖(↑g⁻¹ : M).det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]
    simpa only [hdet, one_mul] using h
  refine (Matrix.norm_le_iff (zero_le_one.trans (le_max_left 1 b))).mpr ?_
  intro a i
  let z := (g : M) a i
  have hbz : ‖z • (↑g⁻¹ : M)‖ ≤ r := by
    apply (Matrix.norm_le_iff hr).mpr
    intro j k
    calc
      ‖(z • (↑g⁻¹ : M)) j k‖ = ‖((g : M) * Matrix.single i j 1 * (↑g⁻¹ : M) : M) a k‖ := by
        rw [matrix_conjugation_single_apply]
        rfl
      _ ≤ ‖(g : M) * Matrix.single i j 1 * (↑g⁻¹ : M)‖ :=
        Matrix.norm_entry_le_entrywise_sup_norm _
      _ ≤ r := hconj i j
  have hc : ‖(z • (↑g⁻¹ : M)).det‖ ≤ b := by
    have he := hb ⟨_, by simpa [Metric.mem_closedBall, dist_zero_right] using hbz, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using he
  rw [Matrix.det_smul, norm_mul, norm_pow, hinv, mul_one] at hc
  by_cases hz : ‖z‖ ≤ 1
  · exact hz.trans (le_max_left _ _)
  · exact ((le_self_pow₀ (le_of_not_ge hz) (Fintype.card_ne_zero)).trans hc).trans
      (le_max_right _ _)

/-- A subgroup of the complex general linear group with uniformly bounded
conjugation on the matrix units and determinant of unit modulus has
compact closure. -/
theorem matrixSubgroup_isCompact_closure_of_bounded_conjugation
    (L : Subgroup G) (r : ℝ) (hr : 0 ≤ r)
    (hdet : ∀ g ∈ L, ‖(g : M).det‖ = 1)
    (hconj : ∀ g ∈ L, ∀ i j,
      ‖(g : M) * Matrix.single i j 1 * (↑g⁻¹ : M)‖ ≤ r) :
    IsCompact (L.topologicalClosure : Set G) := by
  obtain ⟨c, _, hc⟩ := matrix_norm_le_of_bounded_conjugation (n := n) r hr
  let S := Metric.closedBall (0 : M) c
  let K := (Units.embedProduct M) ⁻¹'
    (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S))
  have hK : IsCompact K :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      ((isCompact_closedBall _ _).prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr
        (isCompact_closedBall _ _)))
  have hLK : (L : Set G) ⊆ K := by
    intro g hg
    change (g : M) ∈ S ∧ (↑g⁻¹ : M) ∈ S
    constructor
    · simpa [S, Metric.mem_closedBall, dist_zero_right] using hc g (hdet g hg) (hconj g hg)
    · have hg' := L.inv_mem hg
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hc g⁻¹ (hdet g⁻¹ hg') (hconj g⁻¹ hg')
  exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hLK)

/-- Averaging over the closure of such a subgroup supplies an invariant
positive Hermitian form on its defining representation. -/
theorem matrixSubgroup_exists_positive_form_of_bounded_conjugation
    (L : Subgroup G) (r : ℝ) (hr : 0 ≤ r)
    (hdet : ∀ g ∈ L, ‖(g : M).det‖ = 1)
    (hconj : ∀ g ∈ L, ∀ i j,
      ‖(g : M) * Matrix.single i j 1 * (↑g⁻¹ : M)‖ ≤ r) :
    ∃ b : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ,
      b.IsSymm ∧ (∀ g ∈ L, ∀ v w, b ((g : M) *ᵥ v) ((g : M) *ᵥ w) = b v w) ∧
      ∀ v, v ≠ 0 → 0 < (b v v).re := by
  let K := L.topologicalClosure
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    (matrixSubgroup_isCompact_closure_of_bounded_conjugation L r hr hdet hconj)
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let e : (n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ n := (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm
  let ρ : Representation ℂ K (EuclideanSpace ℂ n) :=
    ((Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).trans
      (e.conjAlgEquiv ℂ)).toAlgHom.toMonoidHom.comp ((Units.coeHom M).comp K.subtype)
  have hρ_apply (k : K) (v : n → ℂ) : ρ k (e v) = e ((↑(k : G) : M) *ᵥ v) := by
    change e ((↑(k : G) : M) *ᵥ e.symm (e v)) = _
    rw [e.symm_apply_apply]
  have hρ (v : EuclideanSpace ℂ n) : Continuous fun k ↦ ρ k v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp only [hρ_apply]
    apply (PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).comp
    apply continuous_pi
    intro i
    change Continuous fun k : K ↦ ∑ j, (↑(k : G) : M) i j * w j
    fun_prop
  let b := averagedHermitianForm ρ hρ
  refine ⟨(b.compl₂ e.toLinearMap).comp e.toLinearMap, ?_, ?_, ?_⟩
  · exact ⟨fun v w ↦ (averagedHermitianForm_symm ρ hρ).eq (e v) (e w)⟩
  · intro g hg v w
    let k : K := ⟨g, L.le_topologicalClosure hg⟩
    change b (e ((↑(k : G) : M) *ᵥ v)) (e ((↑(k : G) : M) *ᵥ w)) = b (e v) (e w)
    rw [← hρ_apply k v, ← hρ_apply k w]
    exact averagedHermitianForm_invariant ρ hρ k (e v) (e w)
  · intro v hv
    exact averagedHermitianForm_positive ρ hρ (e v) (fun h ↦ hv (e.injective (h.trans e.map_zero.symm)))

end ClassicalFPP
