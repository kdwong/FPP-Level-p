import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactAdjoints
import AlgebraicFPP.PieriCrossDiagonal

/-! The compact real diagonal and the dual of the maximal grade. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

variable {G : PositiveForm (Fin τ.dim → ℂ)}
  {H : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)} {z : ℂ} {x : Fin τ.dim → ℂ} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}

theorem CompactAdjoints.diagonal (h : C.CompactAdjoints τ G)
    (T : K) (u : (I) → ℝ)
    (he : C.compactMatrixMap T = diagonal (fun a ↦ (u a : ℂ))) :
    IsAdjoint G (typeLie τ T) (typeLie τ T) := by
  choose a ha using fun i : I ↦ C.compact_unit i i rfl
  have ht : T = ∑ i, (u i : ℂ) • a i := by
    apply C.compactMatrixMap_injective
    rw [he,map_sum]
    simp only [map_smul,ha]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    rw [diagonal_apply_ne _ hij,Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have e : ¬ (k = i ∧ k = j) := fun hh ↦ hij (hh.1.symm.trans hh.2)
    simp [Matrix.smul_apply,Matrix.single_apply,e]
  intro y w
  rw [ht,map_sum]
  simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smulₛₗ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e := h (a i) (a i) i i (ha i) (ha i) y w
  change (starRingEnd ℂ (u i : ℂ)) • G.form (typeLie τ (a i) y) w =
    (RingHom.id ℂ (u i : ℂ)) • G.form y (typeLie τ (a i) w)
  rw [Complex.conj_ofReal, RingHom.id_apply, e]

/-- Every diagonal functional on a maximal line is its highest
weight, independently of the chosen real grading diagonal. -/
theorem weight_dual {μ : UnitaryWeight p q}
    (hH : C.compactMatrixMap H = heightMatrix d)
    (hx : HighestGrade (typeLie τ H) z x)
    (hφ : HighestGrade.IsDual (typeLie τ H) z x φ)
    (he : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      typeLie τ T x = (∑ i, μ.matrixEntry i * a i) • x)
    (T : K) (a : (I) → ℂ) (ha : C.compactMatrixMap T = diagonal a) (y : Vᶜ τ) :
    φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y := by
  apply dual_of_commuting hx hφ _ (he T a ha)
  have ht : ⁅H,T⁆ = 0 := by
    apply C.compactMatrixMap_injective
    rw [LieHom.map_lie,map_zero,hH,ha,heightMatrix,Ring.lie_def,sub_eq_zero]
    exact (Matrix.commute_diagonal _ _).eq
  have e := (typeLie τ).map_lie H T
  rw [ht,map_zero,Ring.lie_def] at e
  exact sub_eq_zero.mp e.symm

end UnitaryMatrixCoordinates

end ClassicalFPP
