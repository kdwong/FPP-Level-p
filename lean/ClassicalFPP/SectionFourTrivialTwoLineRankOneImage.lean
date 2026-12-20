import ClassicalFPP.SectionFourTrivialActualWallRows
import ClassicalFPP.SectionFourTrivialWallRotationAcrossAxes
import ClassicalFPP.SectionFourCompactMatrixCovariance
import ClassicalFPP.SectionFourTrivialLocalWeights
import ClassicalFPP.DiagonalWeightSubmodule
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.SectionFourTrivialRelativeWallEvaluation
import ClassicalFPP.SectionFourTrivialTwoLineEvaluationTransfer
import ClassicalFPP.SectionFourTrivialActualTwoLineLocalDifferential

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv CategoryTheory
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

/-- The eigenspace for an integer compact weight in the rank-one
realization is contained in the line with the corresponding index. -/
theorem rankOneCompact_eigenspace_le_span (a q j : ℤ) (hj : a + 2 * j = q) :
    Module.End.eigenspace (rankOneCompactCartan a) (q : ℂ) ≤
      Submodule.span ℂ {rankOneCompactWeightVector j} := by
  classical
  intro x hx
  have he := Module.End.mem_eigenspace_iff.mp hx
  have hcoord (z : ℤ) : rankOneCompactCartan a x z = ((a + 2 * z : ℤ) : ℂ) * x z := by
    let π : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lapply z
    change (π.comp (rankOneCompactCartan a)) x = (((a + 2 * z : ℤ) : ℂ) • π) x
    apply LinearMap.congr_fun
    apply Finsupp.lhom_ext'
    intro r
    apply LinearMap.ext_ring
    change rankOneCompactCartan a (rankOneCompactWeightVector r) z =
      ((a + 2 * z : ℤ) : ℂ) * rankOneCompactWeightVector r z
    rw [rankOneCompactCartan_weightVector]
    by_cases hr : r = z
    · subst r
      rfl
    · simp [rankOneCompactWeightVector, Finsupp.single_apply, hr, Ne.symm hr]
  have hz (z : ℤ) (hzj : z ≠ j) : x z = 0 := by
    have hc := congrArg (fun y : ℤ →₀ ℂ ↦ y z) he
    rw [hcoord, Finsupp.smul_apply, smul_eq_mul] at hc
    have hn : (((a + 2 * z : ℤ) : ℂ) - (q : ℂ)) ≠ 0 := by
      intro hn
      have h := Int.cast_injective (α := ℂ) (sub_eq_zero.mp hn)
      omega
    exact (mul_eq_zero.mp (by rw [sub_mul, hc, sub_self])).resolve_left hn
  have hsingle : x = x j • rankOneCompactWeightVector j := by
    ext z
    by_cases h : z = j
    · subst z
      simp [rankOneCompactWeightVector, Finsupp.smul_apply]
    · simp [hz z h, rankOneCompactWeightVector, Finsupp.smul_apply, Finsupp.single_apply, h, Ne.symm h]
  rw [hsingle]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- A map intertwining the infinitesimal compact rotations sends the
specified constituent into the admissible weight span of the algebraic
rank-one realization. Its image is therefore separated by the
normalized rank-one intertwiner on that span. -/
theorem twoLineWall_injOn_image_of_rankOneCompact
    {V S T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T]
    (p : ℤ) (hp : p = 0 ∨ p = 1) (R : Module.End ℂ V) (H : Module.End ℂ S)
    (U : Submodule ℂ V)
    (hU : U ≤ ⨆ q : {q : ℤ // q ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})},
      R.eigenspace (q.val : ℂ))
    (f : V →ₗ[ℂ] S) (hf : H.comp f = f.comp R)
    (e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S)
    (he : H.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan p))
    (A : S →ₗ[ℂ] T)
    (hA : Set.InjOn A (e '' (Submodule.span ℂ (rankOneCompactWeightVector ''
      (if p = 0 then ({-1, 0, 1} : Set ℤ) else {-1, 0})) : Set (ℤ →₀ ℂ)))) :
    Set.InjOn A (f '' (U : Set V)) := by
  classical
  let Q : Set ℤ := if p = 0 then {-2, 0, 2} else {-1, 1}
  let J : Set ℤ := if p = 0 then {-1, 0, 1} else {-1, 0}
  let M := Submodule.span ℂ (rankOneCompactWeightVector '' J)
  have hindex (q : Q) : ∃ j ∈ J, p + 2 * j = q.val := by
    rcases hp with rfl | rfl
    · have hq := q.property
      simp only [Q, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq
      · exact ⟨-1, by simp [J], by omega⟩
      · exact ⟨0, by simp [J], by omega⟩
      · exact ⟨1, by simp [J], by omega⟩
    · have hq := q.property
      simp only [Q, one_ne_zero, if_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq
      · exact ⟨-1, by simp [J], by omega⟩
      · exact ⟨0, by simp [J], by omega⟩
  have hmem : U ≤ M.comap (e.symm.toLinearMap.comp f) := by
    apply hU.trans
    apply iSup_le
    intro q x hx
    obtain ⟨j, hj, heq⟩ := hindex q
    have hx := Module.End.mem_eigenspace_iff.mp hx
    have heig : e.symm (f x) ∈ Module.End.eigenspace (rankOneCompactCartan p) (q.val : ℂ) := by
      apply Module.End.mem_eigenspace_iff.mpr
      apply e.injective
      have hz := LinearMap.congr_fun he (e.symm (f x))
      change H (e (e.symm (f x))) = e (rankOneCompactCartan p (e.symm (f x))) at hz
      rw [← hz, e.apply_symm_apply, map_smul, e.apply_symm_apply]
      have hh := LinearMap.congr_fun hf x
      change H (f x) = f (R x) at hh
      rw [hh, hx, map_smul]
    have hmemJ : rankOneCompactWeightVector j ∈ rankOneCompactWeightVector '' J :=
      Set.mem_image_of_mem _ hj
    exact (Submodule.span_mono (Set.singleton_subset_iff.mpr hmemJ))
      (rankOneCompact_eigenspace_le_span p q.val j heq heig)
  have hsubset : f '' (U : Set V) ⊆ e '' (M : Set (ℤ →₀ ℂ)) := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨e.symm (f x), hmem hx, e.apply_symm_apply _⟩
  exact hA.mono hsubset

end ClassicalFPP.SectionFour
