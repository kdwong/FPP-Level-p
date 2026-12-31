import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixDirection
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.RationalCompactGKModule

/-! The bound on the paired weights follows by applying a compact Levi
coefficient to a highest-weight module. No highest-weight vector in the
inducing space is needed. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

variable {W : Type} [AddCommGroup W] [Module ℂ W]

include C in
theorem upper_from_coefficient (hψ : D.IsHighestWeight σ ψ)
    (H : D.h) (hneg : ∀ γ : D.h.root, (γ.1 D.positiveElement).re < 0 → (γ.1 H).re ≤ 0)
    (T : (Fin σ.dim → ℂ) →ₗ[ℂ] W) (hT : T ≠ 0) (u : ℂ)
    (he : ∀ z, T (P.compactRationalAction σ.action H z) = u • T z) :
    u.re ≤ (ψ H).re := by
  obtain ⟨v,hv,hc,hp⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ ψ).mp hψ
  obtain ⟨ht,_,hb⟩ := C.compactType_weightEvaluation_of_highestWeight
    (P.compactTypeGKModule C.ambientPoints σ) (P.compactTypeGKModule_irreducible C.ambientPoints σ)
    H hneg ψ v hv hc hp
  by_contra! h
  have hk : (⊤ : Submodule ℂ (Fin σ.dim → ℂ)) ≤ T.ker := by
    rw [← ht]
    refine iSup_le fun z w hw ↦ ?_
    by_cases hz : z = u
    · subst z
      rw [hb _ h] at hw
      have hz' : w = 0 := hw
      rw [hz']
      exact Submodule.zero_mem _
    have e := he w
    have h' : P.compactRationalAction σ.action H w = z • w := Module.End.mem_eigenspace_iff.mp hw
    rw [h',map_smul] at e
    exact Classical.byContradiction fun hn ↦ hz (smul_left_injective ℂ (show T w ≠ 0 from hn) e)
  exact hT (LinearMap.ext fun z ↦ hk (Submodule.mem_top (x := z)))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem prefix_intertwines (T : (Fin σ.dim → ℂ) →ₗ[ℂ] W)
    (d : Fin r → ℤ)
    (h : ∀ i z, T (P.compactRationalAction σ.action (D.h.incl (pairedPlane hr E i)) z) = (d i : ℂ) • T z)
    (k : ℕ) (z : Fin σ.dim → ℂ) :
    T (P.compactRationalAction σ.action (D.h.incl (pairedPrefix hr E k)) z) = (prefixSum d k : ℂ) • T z := by
  simp only [pairedPrefix, prefixSum,map_sum,LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact h i z
  simp

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem prefix_estimate (hy : PlaneRows E.dualBasis p q ψ) (k : ℕ) :
    (ψ (pairedPrefix hr E k)).re ≤
      (prefixSum (fun i ↦ (p i : ℤ) + q (Fin.castLE hr i) + 1) k : ℝ) := by
  simp only [pairedPrefix,map_sum,Complex.re_sum,prefixSum,Int.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  split
  · have hp := hy.1.2 i
    have hq := (hy.2.2 (Fin.castLE hr i)).resolve_right (by simp)
    simp only [Basis.dualBasis_repr] at hp hq
    rw [pairedPlane,map_add,hq]
    rcases hp with hp|⟨_,_,hp⟩ <;> rw [hp] <;> norm_num <;>
      linarith [Nat.cast_nonneg (α := ℝ) (p i)]
  simp

#print axioms upper_from_coefficient
end ClassicalFPP.SectionSeven
