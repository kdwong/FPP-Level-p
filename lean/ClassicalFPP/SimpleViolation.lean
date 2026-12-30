import ClassicalFPP.RationalFirstLevel
import ClassicalFPP.DominantCharacter

/-! A coroot inequality for a simple root remains a simple-root
inequality after simultaneous transport of the parameter and chamber. -/

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix
open private ClassicalFPP.pairing_weyl from ClassicalFPP.DominantCharacter

section Root
variable {J M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ M N)

/-- The properties of a positive system needed at a simple root.
The predicate `pos` will be the transport of the original system by
the Weyl element identifying the two infinitesimal characters. -/
structure SimpleViolation (x : M) (α : J) (pos : J → Prop) : Prop where
  width : 1 < (R.coroot' α x).re
  positive : ∀ β, 0 < (R.coroot' β x).re → pos β
  opposite : ∀ β γ, R.root γ = -R.root β → pos β ∨ pos γ
  simple : ∀ β γ, R.root α = R.root β + R.root γ → pos β → pos γ → False

variable [Finite J] [R.IsCrystallographic] [R.IsReduced]

theorem simpleViolation_of_weyl (b : R.Base) {x : M}
    (dom : ∀ i ∈ b.support, 0 ≤ (R.coroot' i x).re)
    {α : J} (ha : α ∈ b.support) (hout : 1 < (R.coroot' α x).re)
    (w : R.weylGroup) :
    SimpleViolation R (w.val.weightEquiv R R x) (R.weylGroupToPerm w α)
      (fun i ↦ b.IsPos ((R.weylGroupToPerm w).symm i)) := by
  let _ := R.indexNeg
  let σ := R.weylGroupToPerm w
  let W := w.val.weightEquiv R R
  have hw (i) : W (R.root i) = R.root (σ i) := R.weylGroup_apply_root w i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ClassicalFPP.pairing_weyl]
    exact hout
  · intro β
    obtain ⟨i, rfl⟩ := σ.surjective β
    change 0 < (R.coroot' (R.weylGroupToPerm w i) _).re → b.IsPos (σ.symm (σ i))
    rw [ClassicalFPP.pairing_weyl, Equiv.symm_apply_apply]
    intro hi
    by_contra hn
    have h := pairing_nonneg_of_positive R b dom
      ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hn)
    change 0 ≤ (R.toLinearMap x (R.coroot (-i))).re at h
    rw [show R.coroot (-i) = -R.coroot i from R.coroot_eq_neg_iff.mpr rfl,
      map_neg, Complex.neg_re] at h
    exact hi.not_ge (neg_nonneg.mp h)
  · intro β γ he
    obtain ⟨i, rfl⟩ := σ.surjective β
    obtain ⟨j, rfl⟩ := σ.surjective γ
    have hneg : R.root j = -R.root i := W.injective (by rw [map_neg, hw, hw]; exact he)
    have hj : j = -i := R.root_eq_neg_iff.mp hneg
    change b.IsPos (σ.symm (σ i)) ∨ b.IsPos (σ.symm (σ j))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hj, RootPairing.Base.IsPos.neg_iff_not]
    exact em _
  · intro β γ he
    obtain ⟨i, rfl⟩ := σ.surjective β
    obtain ⟨j, rfl⟩ := σ.surjective γ
    have hsum : R.root α = R.root i + R.root j := W.injective (by
      rw [map_add, hw, hw, hw]; exact he)
    change b.IsPos (σ.symm (σ i)) → b.IsPos (σ.symm (σ j)) → False
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro hi hj
    have h := b.height_add (i := i) (j := j) (k := α) hsum
    have hone := RootPairing.Base.height_one_of_mem_support (b := b) ha
    unfold RootPairing.Base.IsPos at hi hj
    omega

end Root


variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- Transport a violation to an arbitrary representative of the given
infinitesimal character. This also applies when the full group is the
residual factor and there is no proper bottom-layer parabolic. -/
theorem character_simpleViolation (G : PositiveCartan (ℂ ⊗[ℝ] g))
    (Λ : G.DominantRealParameter) (x : Dual ℂ G.h)
    (hc : G.centralCharacter x = G.centralCharacter Λ.val.val) (hout : Λ.OutsideFPP) :
    ∃ α pos, SimpleViolation G.rootSystem x α pos := by
  obtain ⟨w, hw⟩ := (G.centralCharacter_eq_iff _ _).mp hc
  have pair (α : G.h.root) : G.rootSystem.coroot' α Λ.val.val = (Λ.pairCoroot α : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans G.rootSystem ℝ ℤ
    exact (G.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ Λ.val
      (G.realRootSystem.coroot α)).symm
  obtain ⟨α, ha, hv⟩ := hout
  rw [hw]
  exact ⟨_, _, simpleViolation_of_weyl G.rootSystem G.rootBase (x := Λ.val.val)
    (fun i hi ↦ by rw [pair, Complex.ofReal_re]; exact Λ.property i hi)
    ha (by rw [pair, Complex.ofReal_re]; exact hv) w⟩

end ClassicalFPP.SectionSix
