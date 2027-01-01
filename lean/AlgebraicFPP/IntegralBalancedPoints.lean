import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedTensors
import AlgebraicFPP.IntegralFlagNumberedBases
import AlgebraicFPP.IntegralTensorAxes

/-! The split line and plane grading elements are fixed by the paired compact points. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Representation
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 710000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven VectorIndex


open SectionSeven.Axes
namespace IntegralDatum

variable {R : IntegralDatum} {G : Type} [Group G]
  {γ : G ≃* G} {ρ : Representation ℂ G R.LargeSpace}
  {σ : Representation ℂ G R.SmallSpace}

local notation "b" => fun i : R.Axis ↦ Pi.basisFun ℂ R.LargeAxis (.inl i)
local notation "c₀" => R.euclidean
local notation "e" => Pi.basisFun ℂ R.Axis


structure BalancedPoints (R : IntegralDatum) {G : Type} [Group G] (γ : G ≃* G)
    (ρ : Representation ℂ G R.LargeSpace) (σ : Representation ℂ G R.SmallSpace) : Prop where
  pairs : PairedRows γ ρ σ R.extendedBasis R.initialBasis
  large : RealMotions γ ρ σ R.extendedBasis
  small : RealMotions γ σ ρ R.initialBasis

variable (R) in
def PreservesBlocks (L : Module.End ℂ R.LargeSpace)
    (S : Module.End ℂ R.SmallSpace) : Prop :=
  let t := fun i ↦ L ((b) i) ⊗ₜ[ℂ] S (R.euclidean i)
  let u := fun i ↦ (b) i ⊗ₜ[ℂ] R.euclidean i
  (∀ j, t (R.realAxis j) = u (R.realAxis j)) ∧
    ∀ j, t (R.plusAxis j) + t (R.minusAxis j) = u (R.plusAxis j) + u (R.minusAxis j)

variable (B : BalancedPoints R γ ρ σ)
include B

theorem BalancedPoints.even (s : Finset R.Axis) (hs : Even s.card) :
    ∃ k : G, γ k = k⁻¹ ∧ R.PreservesBlocks (ρ k) (σ k) ∧
      ∀ i, σ k (R.euclidean i) = halfSign s i • R.euclidean i := by
  obtain ⟨k,hk,he,hs'⟩ := B.pairs.matchedSigns B.large B.small
    (R.realNumbering.toEmbedding.trans (firstAxes R.c R.d)) R.realNumbering.toEmbedding s hs
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,extended,numbered] at he hs'
  exact ⟨k,hk,⟨fun j ↦ he _,fun j ↦ congrArg₂ (· + ·) (he _) (he _)⟩,hs'⟩

theorem BalancedPoints.circle (hf : 0 < R.f) (i : Fin R.r) :
    ∃ k : G, γ k = k⁻¹ ∧ R.PreservesBlocks (ρ k) (σ k) ∧
      PolarAction (σ k) (R.euclidean (R.plusAxis i)) (R.euclidean (R.minusAxis i)) 2 ∧
      ∀ l, l ≠ R.plusAxis i → l ≠ R.minusAxis i → σ k (R.euclidean l) = R.euclidean l := by
  let p := R.realNumbering.toEmbedding.trans (firstAxes R.c R.d)
  let q := R.realNumbering.toEmbedding
  have hn : R.plusAxis i ≠ R.minusAxis i := by intro h; cases h
  let a := R.realAxis ⟨0,hf⟩
  have hi : R.plusAxis i ≠ a := by dsimp only [a]; intro h; cases h
  have hj : R.minusAxis i ≠ a := by dsimp only [a]; intro h; cases h
  obtain ⟨k,hk,h₁,h₂⟩ := B.pairs.single B.large B.small (p.injective.ne hn) (q.injective.ne hn)
    ⟨p a,p.injective.ne hi,p.injective.ne hj⟩ ⟨q a,q.injective.ne hi,q.injective.ne hj⟩
    (Units.mk0 2 (by norm_num)) (by norm_num [map_ofNat])
  obtain ⟨hp,ha⟩ := h₁.pull p
  obtain ⟨hq,hb⟩ := h₂.pull q
  simp only [p,q,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,extended,numbered,
    Units.val_mk0] at hp ha hq hb
  have fix (l) (hl : l ≠ R.plusAxis i) (hl' : l ≠ R.minusAxis i) :
      ρ k ((b) l) ⊗ₜ[ℂ] σ k (R.euclidean l) = (b) l ⊗ₜ[ℂ] R.euclidean l := by
    rw [ha _ hl hl',hb _ hl hl']
  refine ⟨k,hk,⟨fun j ↦ fix _ (by intro h; cases h) (by intro h; cases h),?_⟩,hq,hb⟩
  intro j
  by_cases h : j = i
  · subst j; exact hp.tensor hq (by norm_num)
  exact congrArg₂ (· + ·)
    (fix (R.plusAxis j) (fun h' ↦ h (Sum.inl.inj (Sum.inl.inj h'))) (by intro h; cases h))
    (fix (R.minusAxis j) (by intro h; cases h) (fun h' ↦ h (Sum.inr.inj (Sum.inl.inj h'))))

#print axioms BalancedPoints.circle
#print axioms BalancedPoints.even
end IntegralDatum
end ClassicalFPP.SectionSix
