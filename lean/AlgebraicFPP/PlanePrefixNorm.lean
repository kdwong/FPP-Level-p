import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixBound
import AlgebraicFPP.SpinAxisAction
import ClassicalFPP.SectionSevenCompactRows

/-! Highest weights of a type having a nonzero coefficient on a
positive discrete-series string. -/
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

open RationalComodule
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem odd_on_spin_type (R : SpinTorus D E)
    (hg : ∀ z, atPoint R.z σ.action z = -z) (hψ : D.IsHighestWeight σ ψ)
    (i : Fin r ⊕ Fin b) : ∃ m : ℤ, Odd m ∧ E.dualBasis.repr ψ i = (m : ℂ) / 2 := by
  obtain ⟨v,hv,hw,_⟩ := hψ
  obtain ⟨m,hm,he⟩ := R.on_weight σ.action hv (fun j ↦ ψ (E j)) (fun j ↦ hw (E j))
  refine ⟨m i, Int.not_even_iff_odd.mp (fun h ↦ ?_), ?_⟩
  · have hn : (-1 : ℂ) • v = (1 : ℂ) • v := by
      rw [neg_one_smul,← hg v,he i,h.neg_one_zpow]
    exact (by norm_num : (-1 : ℂ) ≠ 1) (smul_left_injective ℂ hv hn)
  rw [Basis.dualBasis_repr,← hm i]
  ring

structure PlaneCoordinates (D : CompactWeightData P) (E : Basis (Fin r ⊕ Fin b) ℂ D.h) : Prop where
  chamber : PlaneChamber E D.positiveElement
  roots : Set.range (fun γ : D.h.root ↦ γ.1.toLinear) =
    compactRowCoordinateRoots (Fin 0) (fun i ↦ E.dualBasis (.inl i)) ∪
    compactRowCoordinateRoots (Fin 1) (fun i ↦ E.dualBasis (.inr i))
  coroots : ∀ γ : D.h.root, ∃ c : ℂ, ∀ i, E.dualBasis i (D.coroot γ) =
    c * E.dualBasis.repr γ.1.toLinear i
  shift : CompactShift E.dualBasis 0 1
  norm : ∃ c : ℝ, 0 < c ∧ ∀ i j, D.weightForm (E.dualBasis i) (E.dualBasis j) =
    if i = j then c else 0

variable (R : SpinTorus D E) (L : PlaneCoordinates D E)

omit [Q.ambientPair.Presentation] in
include C L in
theorem plane_rows_of_type (hg : ∀ z, atPoint R.z σ.action z = -z) (hψ : D.IsHighestWeight σ ψ) :
    ∃ p q, PlaneRows E.dualBasis p q ψ := by
  have hl := compact_row_bounds C E.dualBasis (ε := 0) Sum.inl Sum.inl_injective hψ
    (fun i ↦ L.chamber.positive _) L.chamber.left (by rw [L.roots]; exact Set.subset_union_left) L.coroots
  have hu := compact_row_bounds C E.dualBasis (ε := 1) Sum.inr Sum.inr_injective hψ
    (fun i ↦ L.chamber.positive _) L.chamber.right (by rw [L.roots]; exact Set.subset_union_right) L.coroots
  have hi := odd_on_spin_type E R hg hψ
  obtain ⟨p,hp⟩ := signed_spin_row (ε := 0) (by decide) (fun i ↦ hi (.inl i)) hl.1 hl.2
  obtain ⟨q,hq⟩ := signed_spin_row (ε := 1) (by decide) (fun i ↦ hi (.inr i)) hu.1 hu.2
  exact ⟨p,q,hp,hq⟩

include C L in
theorem plane_prefix_inequality (hψ : D.IsHighestWeight σ ψ)
    (hy : PlaneRows E.dualBasis p q ψ)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (T : (Fin σ.dim → ℂ) →ₗ[ℂ] W) (hT : T ≠ 0)
    (d : Fin r → ℤ) (hd : ∀ i, (a i : ℤ) + 1 ≤ d i)
    (h : ∀ i z, T (P.compactRationalAction σ.action (D.h.incl (pairedPlane hr E i)) z) =
      (d i : ℂ) • T z)
    (k : ℕ) (hk : k ≤ r) : prefixSum (fun i ↦ (a i : ℤ)) k ≤
      prefixSum (fun i ↦ (p i : ℤ) + q (Fin.castLE hr i)) k := by
  have hg (γ : D.h.root) (hn : (γ.1 D.positiveElement).re < 0) :
      (γ.1 (pairedPrefix hr E k)).re ≤ 0 :=
    L.chamber.dominant hr E hk (γ := γ.1.toLinear)
      (L.roots ▸ Set.mem_range_self γ) hn
  have hh := (upper_from_coefficient C hψ _ hg T hT _ (prefix_intertwines hr E T d h k)).trans
    (prefix_estimate hr E hy k)
  rw [Complex.intCast_re,Int.cast_le] at hh
  apply le_of_add_le_add_right (a := prefixSum (fun _ : Fin r ↦ (1 : ℤ)) k)
  simp only [prefixSum,← Finset.sum_add_distrib] at hh ⊢
  refine le_trans (b := ∑ i : Fin r, if i.val < k then d i else 0) ?_ (hh.trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    split <;> simp [hd i]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

#print axioms plane_prefix_inequality
end ClassicalFPP.SectionSeven
