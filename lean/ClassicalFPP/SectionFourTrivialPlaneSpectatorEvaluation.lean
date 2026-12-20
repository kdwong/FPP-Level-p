import ClassicalFPP.SectionFourPlaneInducedTransition
import ClassicalFPP.SectionFourPlaneDiscreteRationalModule
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The plane transition with arbitrary unchanged inducing factors. -/

noncomputable section

open LieAlgebra LieModule Module
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D W : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]

local notation "H" => LieModule.toEnd ℂ planeLie D planeH
local notation "E" => LieModule.toEnd ℂ planeLie D planeE
local notation "F" => LieModule.toEnd ℂ planeLie D planeF

/-- The fibre has zero eigenspaces for real weights strictly between
the two lowest signed circle degrees. The extremal eigenspaces may
have arbitrary multiplicity. -/
def PlaneFibreInteriorWeightsVanish (k : ℕ) : Prop :=
  ∀ q : ℝ, -(k : ℝ) < q → q < k → ∀ z : D, H z = (q : ℂ) • z → z = 0

/-- In the closed interval of circle weights of the raised compact
constituent only the two extremal fibre weights can occur. -/
def PlaneFibreSmallWeights (k : ℕ) : Prop :=
  ∀ q : ℝ, -(k : ℝ) - 1 ≤ q → q ≤ (k : ℝ) + 1 →
    q ≠ (k : ℝ) → q ≠ -(k : ℝ) → ∀ z : D, H z = (q : ℂ) • z → z = 0

theorem PlaneFibreSmallWeights.interior {k : ℕ} (h : PlaneFibreSmallWeights (D := D) k) :
    PlaneFibreInteriorWeightsVanish (D := D) k := by
  intro q hlo hhi z hz
  exact h q (by linarith) (by linarith) hhi.ne hlo.ne' z hz

/-- An irreducible compact Lie constituent with highest circle degree
at most `k + 1` contributes to the inducing evaluation only in degrees
`k` and `k + 1`. -/
theorem planeDegree_eq_of_contributing_evaluation [Module.Finite ℂ W]
    [LieModule.IsIrreducible ℂ compactLie W]
    (k l : ℕ) (hkl : l ≤ k + 1) (hs : PlaneFibreSmallWeights (D := D) k)
    (u : W) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (l : ℂ)))
    (φ : W →ₗ[ℂ] D) (hφ : φ ≠ 0)
    (hc : IsPlaneCartanEvaluation φ) :
    l = k ∨ l = k + 1 := by
  by_contra! hne
  have hlt : l < k := by omega
  apply hφ
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (l : ℂ)) u P]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ j) u) = 0
  by_cases hj : j ≤ 2 * l
  · have hl : (l : ℝ) < k := by exact_mod_cast hlt
    have hj' : (j : ℝ) ≤ 2 * l := by exact_mod_cast hj
    apply hs.interior ((l : ℝ) - j) (by linarith) (by linarith)
    change ⁅planeH, φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ j) u)⁆ = _
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast] using
      planeEvaluation_lowering_eigenvector φ hc (l : ℂ) u P j
  · rw [highest_string_zero_of_gt (2 * l) u
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using P) j (by omega), map_zero]

/-- Tensoring with any unchanged coefficient preserves the absence
of interior weights in the discrete plane. -/
theorem planeFibreSmallWeights_of_tensor
    {T : Type*} [AddCommGroup T] [Module ℂ T] (k : ℕ)
    (e : D ≃ₗ[ℂ] (planeDiscreteCarrier ⊗[ℂ] T))
    (he : ∀ z, e (H z) = (planeDiscreteH k).rTensor T (e z)) :
    PlaneFibreSmallWeights (D := D) k := by
  classical
  intro q hlo hhi hn_pos hn_neg z hz
  let b : Basis ((Bool × ℕ) × Module.Free.ChooseBasisIndex ℂ T) ℂ
      (planeDiscreteCarrier ⊗[ℂ] T) :=
    (Finsupp.basisSingleOne : Basis (Bool × ℕ) ℂ planeDiscreteCarrier).tensorProduct
      (Module.Free.chooseBasis ℂ T)
  let ν (i : (Bool × ℕ) × Module.Free.ChooseBasisIndex ℂ T) := planeDiscreteWeight k i.1.1 i.1.2
  have hB (i) : (planeDiscreteH k).rTensor T (b i) = ν i • b i := by
    rcases i with ⟨⟨s,n⟩,j⟩
    change (planeDiscreteH k).rTensor T (b ((s,n),j)) = _
    rw [show b ((s,n),j) = planeDiscreteBasis s n ⊗ₜ[ℂ] (Module.Free.chooseBasis ℂ T j) from
      Module.Basis.tensorProduct_apply _ _ _ _, LinearMap.rTensor_tmul, planeDiscreteH_basis,
      TensorProduct.smul_tmul']
  by_contra hne
  have h0 : e z ≠ 0 := fun hz ↦ hne (e.injective (hz.trans (map_zero e).symm))
  have hHz : (planeDiscreteH k).rTensor T (e z) = (q : ℂ) • e z := by
    rw [← he, hz, map_smul]
  obtain ⟨⟨⟨s,n⟩,j⟩, hi⟩ := spanning_eigenvalue_mem ((planeDiscreteH k).rTensor T)
    b ν hB b.span_eq (q : ℂ) (e z) h0 hHz
  have hiR := congrArg Complex.re hi
  have hn : n = 0 := by
    by_contra hn
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    cases s <;> norm_num [ν, planeDiscreteWeight] at hiR <;> linarith
  subst n
  cases s
  · apply hn_neg
    simpa [ν, planeDiscreteWeight] using hiR
  · apply hn_pos
    simpa [ν, planeDiscreteWeight] using hiR
private theorem planeSpectator_raise (q : ℂ) (z : D) (h : H z = q • z) :
    H (E z) = (q + 2) • E z := by
  change ⁅planeH, ⁅planeE, z⁆⁆ = (q + 2) • ⁅planeE, z⁆
  change ⁅planeH, z⁆ = q • z at h
  rw [leibniz_lie, plane_sl2.lie_h_e_smul ℂ, smul_lie, h, lie_smul]
  module

theorem planeSpectator_lower (q : ℂ) (z : D) (h : H z = q • z) :
    H (F z) = (q - 2) • F z := by
  change ⁅planeH, ⁅planeF, z⁆⁆ = (q - 2) • ⁅planeF, z⁆
  change ⁅planeH, z⁆ = q • z at h
  rw [leibniz_lie, plane_sl2.lie_lie_smul_f ℂ, neg_lie, smul_lie, h, lie_smul]
  module

variable [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

/-- Compact Frobenius evaluation from the type of degree $k$ has its
image in the sum of the two extremal circle eigenspaces. -/
theorem planeEvaluation_mem_extremal_eigenspaces (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hv : PlaneFibreInteriorWeightsVanish (D := D) k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (z : W) :
    φ z ∈ (H).eigenspace (k : ℂ) ⊔ (H).eigenspace (-(k : ℂ)) := by
  let R := (H).eigenspace (k : ℂ) ⊔ (H).eigenspace (-(k : ℂ))
  let L := LieModule.toEnd ℂ compactLie W loweringF
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hz : z ∈ Submodule.span ℂ (Set.range (fun m : ℕ ↦ (L ^ m) v)) := by
    change z ∈ Submodule.span ℂ (Set.range (fun m : ℕ ↦
      ((LieModule.toEnd ℂ compactLie W loweringF) ^ m) v))
    rw [hspan]
    trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    have h := planeEvaluation_lowering_eigenvector φ hφ (k : ℂ) v P m
    by_cases hm : m ≤ 2 * k
    · rcases hm.eq_or_lt with hm | hm
      · apply le_sup_right (a := (H).eigenspace (k : ℂ))
        apply Module.End.mem_eigenspace_iff.mpr
        change H (φ ((L ^ m) v)) = _
        change H (φ ((L ^ m) v)) = _ at h
        have hcoeff : (k : ℂ) - (m : ℂ) = -(k : ℂ) := by
          rw [hm, Nat.cast_mul, Nat.cast_ofNat]
          ring
        exact hcoeff ▸ h
      · by_cases h₀ : m = 0
        · apply le_sup_left (b := (H).eigenspace (-(k : ℂ)))
          apply Module.End.mem_eigenspace_iff.mpr
          change H (φ ((L ^ m) v)) = _ at h
          simpa [h₀] using h
        · have hmR : (m : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hm
          have hm₀ : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h₀
          have hzero := hv ((k : ℝ) - (m : ℝ)) (by linarith) (by linarith)
            (φ ((L ^ m) v)) (by simpa using h)
          rw [hzero]
          exact R.zero_mem
    · have P' : compact_sl2.HasPrimitiveVectorWith v ((2 * k : ℕ) : ℂ) := by simpa using P
      change φ (((LieModule.toEnd ℂ compactLie W loweringF) ^ m) v) ∈ R
      rw [highest_string_zero_of_gt (2 * k) v P' m (lt_of_not_ge hm), map_zero]
      exact R.zero_mem
  | zero => simpa only [map_zero] using R.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact R.add_mem h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact R.smul_mem c h

/-- The derived plane term raises an extremal weight by two in
absolute value. The target of degree $k+1$ has no such weight. -/
theorem derivedPlaneEvaluation_vanishes_on_target_of_interior
    (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 2 ≤ k)
    (hS : PlaneFibreInteriorWeightsVanish (D := D) k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (z : symmetricTracefree ⊗[ℂ] W) (hz : z ∈ targetSubmodule (k : ℂ) v) :
    derivedPlaneEvaluation φ z = 0 := by
  let R := (H).eigenspace ((k : ℂ) + 2) ⊔ (H).eigenspace (-(k : ℂ) - 2)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF (t : D) (ht : H t = (k : ℂ) • t) : F t = 0 :=
    hS ((k : ℝ) - 2) (by linarith) (by linarith) _ (by simpa using planeSpectator_lower (k : ℂ) t ht)
  have hE (t : D) (ht : H t = -(k : ℂ) • t) : E t = 0 :=
    hS (-(k : ℝ) + 2) (by linarith) (by linarith) _ (by simpa using planeSpectator_raise (-(k : ℂ)) t ht)
  have hR (z : symmetricTracefree ⊗[ℂ] W) : derivedPlaneEvaluation φ z ∈ R := by
    induction z using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using R.zero_mem
    | add _ _ h₁ h₂ => rw [map_add]; exact R.add_mem h₁ h₂
    | tmul Y w =>
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (planeEvaluation_mem_extremal_eigenspaces φ hφ k hS v P w)
      rw [derivedPlaneEvaluation_tmul, ← hab, planeSymmetricPart_eq_roots, add_lie, smul_lie,
        smul_lie, lie_add, lie_add]
      change _ • (E a + E b) + _ • (F a + F b) ∈ R
      have ha' := Module.End.mem_eigenspace_iff.mp ha
      have hb' := Module.End.mem_eigenspace_iff.mp hb
      rw [hE b hb', hF a ha', add_zero, zero_add]
      apply Submodule.mem_sup.mpr
      refine ⟨_, Submodule.smul_mem _ _ ?_, _, Submodule.smul_mem _ _ ?_, rfl⟩
      · exact Module.End.mem_eigenspace_iff.mpr (planeSpectator_raise (k : ℂ) a ha')
      · exact Module.End.mem_eigenspace_iff.mpr (planeSpectator_lower (-(k : ℂ)) b hb')
  have Q := targetHighest_primitive φ hK v P hv
  have QN : compact_sl2.HasPrimitiveVectorWith (targetHighest (k : ℂ) v)
      ((2 * (k + 1) : ℕ) : ℂ) := by simpa using Q
  have hspan := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans
    ((2 * (k + 1) : ℕ) : ℂ) (targetHighest (k : ℂ) v) QN
  change z ∈ (LieSubmodule.lieSpan ℂ compactLie {targetHighest (k : ℂ) v}).toSubmodule at hz
  rw [← hspan] at hz
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h => simp [h]
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    change derivedPlaneEvaluation φ
      (((LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) loweringF) ^ m)
        (targetHighest (k : ℂ) v)) = 0
    by_cases hm : m ≤ 2 * (k + 1)
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hR _)
      have hmem : derivedPlaneEvaluation φ
          (((LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) loweringF) ^ m)
            (targetHighest (k : ℂ) v)) ∈ Submodule.span ℂ ({a, b} : Set D) := by
        rw [← hab]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      have hmR : (m : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hm
      refine outer_eigenvector_eq_zero H ((k : ℝ) + 2) a b
        (by simpa using Module.End.mem_eigenspace_iff.mp ha)
        (by simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, neg_add_rev,
          sub_eq_add_neg, add_comm] using Module.End.mem_eigenspace_iff.mp hb)
        ((k : ℂ) + 1 - (m : ℂ)) ?_ ?_ _ hmem ?_
      · norm_num <;> linarith
      · norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      · change ⁅planeH, _⁆ = _
        exact planeEvaluation_lowering_eigenvector (derivedPlaneEvaluation φ)
          (derivedPlaneEvaluation_cartan φ hφ) ((k : ℂ) + 1) (targetHighest (k : ℂ) v) Q m
    · rw [highest_string_zero_of_gt (2 * (k + 1)) (targetHighest (k : ℂ) v) QN m (lt_of_not_ge hm), map_zero]

/-- Both transition coefficients are computed on the same target
evaluation, with the full tensor of inducing coefficients retained. -/
theorem realPlane_inducing_evaluations_of_interior
    (φ : W →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 2 ≤ k)
    (hS : PlaneFibreInteriorWeightsVanish (D := D) k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0) (x t : ℂ) :
    let ι := (targetSubmodule (k : ℂ) v).incl.toLinearMap
    ((fullPlaneInducingEvaluation φ x t).comp ι =
      (x - t + ((k : ℂ) + 1) / 2) • (detectionEvaluation φ).comp ι) ∧
    ((oppositePlaneInducingEvaluation φ x t).comp ι =
      (x - t - ((k : ℂ) + 1) / 2) • (detectionEvaluation φ).comp ι) := by
  intro ι
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd (z : targetSubmodule (k : ℂ) v) : derivedPlaneEvaluation φ z.val = 0 :=
    derivedPlaneEvaluation_vanishes_on_target_of_interior φ hφ k hk hS v P hv z.val z.property
  constructor
  · apply LinearMap.ext
    intro z
    change fullPlaneInducingEvaluation φ x t z.val = _
    rw [fullPlaneInducingEvaluation, LinearMap.add_apply, hd, zero_add]
    exact LinearMap.congr_fun (normalizedPlaneEvaluation_on_target φ hk' v P hv (x - t)) z
  · apply LinearMap.ext
    intro z
    have hc := LinearMap.congr_fun (targetSubmodule_crossCasimir φ hk' v P hv) z
    change compactCrossCasimir z.val = (2 - (k : ℂ)) • z.val at hc
    change derivedPlaneEvaluation φ z.val + (x - t - 3 / 2) • detectionEvaluation φ z.val +
        (1 / 2 : ℂ) • detectionEvaluation φ (compactCrossCasimir z.val) =
      (x - t - ((k : ℂ) + 1) / 2) • detectionEvaluation φ z.val
    rw [hd, hc, map_smul]
    module
section Transition

open Representation

variable {K S T : Type*} [Group K] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup T] [Module ℂ T]
  (π : Representation ℂ K S) (π' : Representation ℂ K T)
  (τ : Representation ℂ K W) (α : Representation ℂ K symmetricTracefree)
  (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : Mat →ₗ⁅ℂ⁆ Module.End ℂ T)
  (ε : S →ₗ[ℂ] D) (ε' : T →ₗ[ℂ] D)
  (A : π.IntertwiningMap π')

/-- On the raised compact type the normalized wall exchange multiplies
inducing evaluation by the quotient of its two scalar coefficients.
The source and opposite modules may have different carriers. -/
theorem planeWall_evaluation_transition
    (hA : ∀ Y z, A (Γ Y z) = Γ' Y (A z))
    (hsep : ∀ z z' : S, (∀ g, ε (π g z) = ε (π g z')) → z = z')
    (hΓ : ∀ g (Y : symmetricTracefree) z, π g (Γ Y.val z) = Γ (α g Y).val (π g z))
    (L : τ.IntertwiningMap π) (L' : τ.IntertwiningMap π')
    (hAL : ∀ z, A (L z) = L' z) (hφ' : ε'.comp L'.toLinearMap = ε.comp L.toLinearMap)
    (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (z : S), ε (Γ Y.val z) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε z))
    (hP' : ∀ (Y : oppositePlaneParabolic) (z : T), ε' (Γ' Y.val z) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε' z))
    (hK : ∀ (X : compactLie) (z : W), Γ X.val (L z) = L ⁅X, z⁆)
    (hK' : ∀ (X : compactLie) (z : W), Γ' X.val (L' z) = L' ⁅X, z⁆)
    (k : ℕ) (hk : 2 ≤ k) (hS : PlaneFibreInteriorWeightsVanish (D := D) k)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : ε (L v) ≠ 0)
    (τ₁ : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ₁ : ∀ g z, (τ₁ g z).val = (α.tprod τ) g z.val)
    (f : τ₁.IntertwiningMap π)
    (hf : ε.comp f.toLinearMap = (detectionEvaluation (ε.comp L.toLinearMap)).comp
      (targetSubmodule (k : ℂ) v).incl.toLinearMap)
    (hden : x - t + ((k : ℂ) + 1) / 2 ≠ 0) :
    ε'.comp (A.comp f).toLinearMap =
      ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • ε.comp f.toLinearMap := by
  let d_pos := x - t + ((k : ℂ) + 1) / 2
  let d_neg := x - t - ((k : ℂ) + 1) / 2
  let φ := ε.comp L.toLinearMap
  let ι := (targetSubmodule (k : ℂ) v).incl.toLinearMap
  let J := planeRepresentationTargetMap π α τ Γ L hΓ k v τ₁ hτ₁
  have hφ : IsPlaneCartanEvaluation φ := planeInducedEvaluation_cartan Γ ε L.toLinearMap x t hP hK
  obtain ⟨hp, hm⟩ := realPlane_inducing_evaluations_of_interior φ hφ k hk hS v P hv x t
  have h_pos : ε.comp J.toLinearMap = d_pos • ε.comp f.toLinearMap := by
    change ε.comp ((planeInducedTensorAction Γ L.toLinearMap).comp ι) = _
    rw [← LinearMap.comp_assoc, planeInducedTensorAction_evaluation Γ ε L.toLinearMap x t hP hK, hp, hf]
  have h_neg : ε'.comp (A.comp J).toLinearMap = d_neg • ε.comp f.toLinearMap := by
    have hJ : A.toLinearMap.comp J.toLinearMap = (planeInducedTensorAction Γ' L'.toLinearMap).comp ι := by
      have ht : A.toLinearMap.comp (planeInducedTensorAction Γ L.toLinearMap) =
          planeInducedTensorAction Γ' L'.toLinearMap := by
        apply TensorProduct.ext'
        intro Y z
        change A (Γ Y.val (L z)) = Γ' Y.val (L' z)
        rw [hA, hAL]
      change A.toLinearMap.comp ((planeInducedTensorAction Γ L.toLinearMap).comp ι) = _
      rw [← LinearMap.comp_assoc, ht]
    rw [show (A.comp J).toLinearMap = A.toLinearMap.comp J.toLinearMap from rfl, hJ, ← LinearMap.comp_assoc,
      oppositePlaneInducedTensorAction_evaluation Γ' ε' L'.toLinearMap x t hP' hK', hφ', hm, hf]
  have hJf : J = d_pos • f := by
    ext z
    apply hsep
    intro g
    change ε (π g (J z)) = ε (π g ((d_pos • f) z))
    rw [← IntertwiningMap.isIntertwining τ₁ π J g z,
      ← IntertwiningMap.isIntertwining τ₁ π (d_pos • f) g z]
    exact (LinearMap.congr_fun h_pos (τ₁ g z)).trans (map_smul ε d_pos (f (τ₁ g z))).symm
  rw [hJf] at h_neg
  have h_neg' : d_pos • ε'.comp (A.comp f).toLinearMap = d_neg • ε.comp f.toLinearMap := by
    apply LinearMap.ext
    intro z
    have hz : ε' (A ((d_pos • f) z)) = d_neg • ε (f z) :=
      LinearMap.congr_fun h_neg z
    change d_pos • ε' (A (f z)) = d_neg • ε (f z)
    simpa only [IntertwiningMap.smul_apply, map_smul] using hz
  have h := congrArg (fun B : (targetSubmodule (k : ℂ) v) →ₗ[ℂ] D ↦ d_pos⁻¹ • B) h_neg'
  rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_smul] at h
  simpa only [d_pos, d_neg, div_eq_mul_inv, mul_comm] using h

end Transition
end ClassicalFPP.SectionFour.RealPlane
