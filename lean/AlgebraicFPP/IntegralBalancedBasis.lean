import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralBalancedPoints

/-! Actions on the isotropic basis, with the parity correction on a free real axis. -/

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


private theorem eigen_plane {S : Module.End ℂ R.SmallSpace} {i : Fin R.r} {z : ℂ}
    (h : PolarAction S (R.euclidean (R.plusAxis i)) (R.euclidean (R.minusAxis i)) z) :
    S ((e) (R.plusAxis i)) = z • (e) (R.plusAxis i) ∧
    S ((e) (R.minusAxis i)) = z⁻¹ • (e) (R.minusAxis i) := by
  have hp := h.positive
  have hn := h.negative
  rw [euclidean_pos] at hp
  rw [euclidean_neg,map_smul,smul_comm z⁻¹ (2:ℂ)] at hn
  exact ⟨hp,smul_right_injective R.SmallSpace (show (2:ℂ) ≠ 0 by norm_num) hn⟩

private theorem fixed_plane {S : Module.End ℂ R.SmallSpace} {i : Fin R.r}
    (h : S (R.euclidean (R.plusAxis i)) = R.euclidean (R.plusAxis i))
    (h' : S (R.euclidean (R.minusAxis i)) = R.euclidean (R.minusAxis i)) :
    S ((e) (R.plusAxis i)) = (e) (R.plusAxis i) ∧
    S ((e) (R.minusAxis i)) = (e) (R.minusAxis i) := by
  have q : PolarAction S (R.euclidean (R.plusAxis i)) (R.euclidean (R.minusAxis i)) 1 :=
    ⟨by simp [h,h'],by simp [h,h']⟩
  simpa using eigen_plane q

private theorem even_sign_count (s : evenAxisSigns (Fin R.f)) :
    Even (Finset.univ.filter fun i ↦ s.val i = -1).card := by
  have hm : ∏ i, s.val i = 1 := s.property
  have hi (i) : (if s.val i = -1 then (-1:ℤˣ) else 1) = s.val i := by
    split
    · exact ‹s.val i = -1›.symm
    · rcases Int.units_eq_one_or (s.val i) with h|h
      · exact h.symm
      contradiction
  have he : (-1:ℤˣ) ^ (Finset.univ.filter fun i ↦ s.val i = -1).card = 1 := by
    rw [←Finset.prod_const, Finset.prod_filter]
    simpa only [hi] using hm
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at he
  exact (by norm_num : (-1 : ℤ) ≠ 1) (congrArg Units.val he : (-1:ℤ) = 1)

variable (B : BalancedPoints R γ ρ σ)
include B

theorem BalancedPoints.plane (hf : 0 < R.f) (i : Fin R.r) :
    ∃ k : G, γ k = k⁻¹ ∧ R.PreservesBlocks (ρ k) (σ k) ∧
      ∀ j, σ k ((e) j) = rotationScalar (R.plusAxis i) (R.minusAxis i) j • (e) j := by
  obtain ⟨k,hk,hg,ha,hb⟩ := B.circle hf i
  have fix (l : Fin R.r) (hl : l ≠ i) := fixed_plane (R := R) (S := σ k) (i := l)
    (hb _ (fun h ↦ hl (Sum.inl.inj (Sum.inl.inj h))) (by intro h; cases h))
    (hb _ (by intro h; cases h) (fun h ↦ hl (Sum.inr.inj (Sum.inl.inj h))))
  have hp := eigen_plane ha
  refine ⟨k,hk,hg,fun j ↦ ?_⟩
  rcases j with (j|j)|j
  · by_cases hj : j = i
    · subst j; simpa [rotationScalar,rotationEntry,plusAxis,minusAxis] using hp.1
    simpa [rotationScalar,rotationEntry,plusAxis,minusAxis,hj] using (fix j hj).1
  · by_cases hj : j = i
    · subst j; simpa [rotationScalar,rotationEntry,plusAxis,minusAxis,one_div] using hp.2
    simpa [rotationScalar,rotationEntry,plusAxis,minusAxis,hj] using (fix j hj).2
  simpa [rotationScalar,rotationEntry,plusAxis,minusAxis,euclidean,realVector,realAxis]
    using hb (R.realAxis j) (by intro h; cases h) (by intro h; cases h)

theorem BalancedPoints.line (s : evenAxisSigns (Fin R.f)) :
    ∃ k : G, γ k = k⁻¹ ∧ R.PreservesBlocks (ρ k) (σ k) ∧
      ∀ j, σ k ((e) j) = signScalar s j • (e) j := by
  let S := (Finset.univ.filter fun i ↦ s.val i = -1).map
    (Function.Embedding.inr : Fin R.f ↪ R.Axis)
  obtain ⟨k,hk,hg,h⟩ := B.even S (by simpa [S] using even_sign_count s)
  have fix (i : Fin R.r) := fixed_plane (R := R) (S := σ k) (i := i)
    ((h _).trans (by simp [S,halfSign,plusAxis]))
    ((h _).trans (by simp [S,halfSign,minusAxis]))
  refine ⟨k,hk,hg,fun j ↦ ?_⟩
  rcases j with (j|j)|j
  · simpa [signScalar,plusAxis] using (fix j).1
  · simpa [signScalar,minusAxis] using (fix j).2
  have he : R.realAxis j ∈ S ↔ s.val j = -1 := by simp [S,realAxis]
  change σ k (R.euclidean (R.realAxis j)) = ((s.val j : ℤ) : ℂ) • R.euclidean (R.realAxis j)
  rw [h,halfSign]
  simp only [he]
  rcases Int.units_eq_one_or (s.val j) with h|h <;> simp [h]

#print axioms BalancedPoints.plane
#print axioms BalancedPoints.line
end IntegralDatum
end ClassicalFPP.SectionSix
