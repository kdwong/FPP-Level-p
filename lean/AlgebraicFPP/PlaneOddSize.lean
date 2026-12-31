import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactFactors
import AlgebraicFPP.PlaneNormalizesSlice

/-! Dimension of the actual odd spin factor, using the compact highest line. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SpinClifford TwoRows
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} {g I J V : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ End ℂ V) (N : I → I → g) (K : J → J → g) (E : Fin r → g)
  (l : Fin r → ℕ)


namespace CompactFactors
variable {d N K E l} [FiniteDimensional ℂ V] (U : CompactFactors d N K E l)
  (e : PairedAxes b J)
local notation "P₁" => polarization U.Φ e (fun _ ↦ Complex.I) Finset.univ

theorem full_spin_size
    (z : V) (hz : z ≠ 0)
    (he : ∀ x : V, (∀ i, d (E i) x = (-Complex.I/2 * topValue l i) • x) →
       (∀ i, d (K (e (i,false)) (e (i,true))) x = (-Complex.I/2) • x) → x ∈ ℂ ∙ z) :
    finrank ℂ U.second = 2 ^ b := by
  let q := U.second.subtype.comp (P₁).subtype
  let v₀ : U.first := ⟨U.u,self_mem _ _⟩
  have hv : v₀ ∈ U.row.space (highestRow l ∅) := by
    rw [U.row.highest]
    exact Submodule.mem_span_singleton_self _
  have hq (x : P₁) : q x ∈ ℂ ∙ z := by
    have eq : q x = U.basis v₀ x.val := (U.rows.mul_at_first x.val).symm
    rw [eq]
    refine he _ (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [U.rotate,U.torus _ _ hv,map_smul,LinearMap.smul_apply,smul_smul]
      rfl
    have hn : e (i,false) ≠ e (i,true) := fun h ↦ Bool.false_ne_true (Prod.mk.inj (e.injective h)).2
    rw [U.spinor _ _ hn,planeJ_source U.Φ Complex.I_mul_I
      (show isotropic U.Φ (e (i,false)) (e (i,true)) Complex.I x.val = 0
        from x.property i (Finset.mem_univ i)),map_smul]
  have hle : finrank ℂ (P₁) ≤ 1 := by
    rw [←finrank_span_singleton (K := ℂ) hz]
    apply (q.codRestrict (ℂ ∙ z) hq).finrank_le_finrank_of_injective
    intro x y hxy
    have eq : q x = q y := congrArg (fun v : (ℂ ∙ z : Submodule ℂ V) ↦ v.val) hxy
    exact Subtype.ext (Subtype.ext eq)
  have h := polarization.dimension U.Φ e (fun _ ↦ Complex.I) (fun _ ↦ Complex.I_mul_I) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  have hne : (⟨U.u,self_mem _ _⟩ : U.second) ≠ 0 := fun e ↦ U.nonzero (congrArg Subtype.val e)
  let : Nontrivial U.second := ⟨_,_,hne⟩
  have hp := finrank_pos (R := ℂ) (M := U.second)
  have h₁ : finrank ℂ (P₁) = 1 := by
    by_contra hn
    rw [show finrank ℂ (P₁) = 0 by omega,zero_mul] at h
    exact hp.ne h
  rw [←h,h₁,one_mul]

#print axioms full_spin_size
end CompactFactors
end ClassicalFPP.SectionSeven
