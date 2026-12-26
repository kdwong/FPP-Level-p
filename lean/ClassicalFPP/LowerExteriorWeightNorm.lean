import ClassicalFPP.RadicalRootBasisMatching
import ClassicalFPP.RadicalWeightShift
import ClassicalFPP.StrictNilradicalRootSum
import Mathlib.Data.Finset.Sum

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k.comap Q.u.incl
local notation "T" => Q.noncompactRadicalSubspace

set_option maxHeartbeats 1200000 in
/-- If a transverse exterior weight omits a factor of the determinant, the
shifted weight, after subtraction of any set of compact radical weights,
has strictly smaller squared norm than the prescribed compact parameter. -/
theorem sub_compactRadicalSum_exterior_norm_lt
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (bK : Module.Basis I ℂ K) (bT : Module.Basis J ℂ T)
    (a : I → C.Weight) (b : J → C.Weight)
    (hK : ∀ (i : I) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bK i : K) : Q.u) : 𝔤)⁆ =
        a i H • (((bK i : K) : Q.u) : 𝔤))
    (hT : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bT j : T) : Q.u) : 𝔤)⁆ =
        b j H • (((bT j : T) : Q.u) : 𝔤))
    (μ ν lambdaA : C.Weight) (hlambda : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (s : Finset I) (t : Finset J) (ht : s.Nonempty ∨ (Finset.univ \ t).Nonempty)
    (hμ : μ = ν - (∑ j ∈ t, b j) + C.noncompactShift) :
    let v := ν + 2 • D.rho - ∑ i ∈ s, a i
    D.weightForm v v < D.weightForm (μ + 2 • D.rho) (μ + 2 • D.rho) := by
  classical
  obtain ⟨e, he⟩ := C.exists_radicalRootEquiv_of_weightBases bK bT a b hK hT
  let f : I ⊕ J ↪ Q.C.h.root :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let m : Finset J := Finset.univ \ t
  let S := (s.disjSum m).map f
  have hS : S.Nonempty := by
    rcases ht with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨f (Sum.inl i), Finset.mem_map.mpr ⟨_, Finset.inl_mem_disjSum.mpr hi, rfl⟩⟩
    · exact ⟨f (Sum.inr j), Finset.mem_map.mpr ⟨_, Finset.inr_mem_disjSum.mpr hj, rfl⟩⟩
  have hgrade (α : Q.C.h.root) (hα : α ∈ S) : 0 < (α.1 Q.grading).re := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hα
    exact (e x).property
  have hsum : (∑ α ∈ S, C.root α) = (∑ i ∈ s, a i) + ∑ j ∈ m, b j := by
    dsimp only [S]
    rw [Finset.sum_map, ← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion,
      Finset.sum_map, Finset.sum_map]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i _ ↦ he (Sum.inl i)
    · exact Finset.sum_congr rfl fun j _ ↦ he (Sum.inr j)
  have hm : (∑ j ∈ m, b j) + (∑ j ∈ t, b j) = C.noncompactShift := by
    rw [C.noncompactShift_eq_sum_of_weightBasis bT b hT]
    exact Finset.sum_sdiff (Finset.subset_univ t)
  have hv : μ + 2 • D.rho - (∑ α ∈ S, C.root α) =
      ν + 2 • D.rho - (∑ i ∈ s, a i) := by
    rw [hμ, hsum, ← hm]
    abel
  have hlt := C.sub_nilradicalRootSum_lowestNorm_lt μ lambdaA hlambda hq S hS hgrade
  dsimp only at hlt ⊢
  rwa [hv] at hlt

theorem sub_compactRadicalSum_lowerExterior_norm_lt
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (bK : Module.Basis I ℂ K) (bT : Module.Basis J ℂ T)
    (a : I → C.Weight) (b : J → C.Weight)
    (hK : ∀ (i : I) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bK i : K) : Q.u) : 𝔤)⁆ =
        a i H • (((bK i : K) : Q.u) : 𝔤))
    (hT : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bT j : T) : Q.u) : 𝔤)⁆ =
        b j H • (((bT j : T) : Q.u) : 𝔤))
    (μ ν lambdaA : C.Weight) (hlambda : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (s : Finset I) (t : Finset J) (ht : (Finset.univ \ t).Nonempty)
    (hμ : μ = ν - (∑ j ∈ t, b j) + C.noncompactShift) :
    let v := ν + 2 • D.rho - ∑ i ∈ s, a i
    D.weightForm v v < D.weightForm (μ + 2 • D.rho) (μ + 2 • D.rho) := by
  exact C.sub_compactRadicalSum_exterior_norm_lt bK bT a b hK hT
    μ ν lambdaA hlambda hq s t (Or.inr ht) hμ

end ClassicalFPP.BottomLayerCartan
