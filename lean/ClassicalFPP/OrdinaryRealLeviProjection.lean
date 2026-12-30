import ClassicalFPP.OrdinaryOuterRealParabolic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The Levi projection of the chosen ordinary parabolic preserves its real form. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {α : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C α} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer.parabolicData
local notation "p" => (N).parabolic
local notation "l" => G.levi

/-- The Levi projection of the actual ordinary parabolic carries
real tangents to real tangents. -/
theorem outerProjection_exists_real (Y : J.outerRealParabolic) :
    let X : p := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    ∃ W : g₀, ((N).projection X).val = (1 : ℂ) ⊗ₜ[ℝ] W := by
  intro X
  obtain ⟨H₀, hH₀⟩ := J.ordinaryGrading_real
  let i := LieSubalgebra.inclusion J.levi_le_outer
  let π := (N).projection
  have hcent (v : g) : ⁅J.ordinaryGrading.val, v⁆ = 0 ↔ v ∈ l := by
    rw [← J.ordinaryGrading_levi]
    rfl
  let H : l := ⟨J.ordinaryGrading.val, (hcent _).mp (lie_self _)⟩
  let A := LieAlgebra.ad ℂ p (i H)
  have hπA (v : p) : π (A v) = 0 := by
    change π ⁅i H, v⁆ = 0
    rw [π.map_lie, J.outer_retraction]
    exact Subtype.ext ((hcent _).mpr (π v).property)
  have hker : A.ker = LinearMap.range i.toLinearMap := by
    apply Submodule.ext
    intro v
    constructor
    · intro hv
      have h : ⁅J.ordinaryGrading.val, v.val⁆ = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      exact ⟨⟨v.val, (hcent _).mp h⟩, Subtype.ext rfl⟩
    · rintro ⟨w, rfl⟩
      exact LinearMap.mem_ker.mpr (Subtype.ext ((hcent _).mpr w.property))
  have hrange : LinearMap.range A = LinearMap.ker π.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, rfl⟩
      exact LinearMap.mem_ker.mpr (hπA v)
    · have hA := A.finrank_range_add_finrank_ker
      have hπ := π.toLinearMap.finrank_range_add_finrank_ker
      have hi : Function.Injective i.toLinearMap := fun _ _ h ↦
        Subtype.ext (congrArg (fun z : p ↦ z.val) h)
      rw [hker, LinearMap.finrank_range_of_inj hi] at hA
      have hsur : Function.Surjective π.toLinearMap := fun v ↦
        ⟨i v, J.outer_retraction v⟩
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hπ
      omega
  let U := π X
  have hdiff : X - i U ∈ LinearMap.range A := by
    rw [hrange]
    apply LinearMap.mem_ker.mpr
    change π (X - i U) = 0
    rw [map_sub, J.outer_retraction, sub_self]
  obtain ⟨Z, hZ⟩ := hdiff
  let q := complexificationPart (V := g₀) Complex.imLm
  have hZim : (1 : ℂ) ⊗ₜ[ℝ] q Z.val ∈ p := by
    have hz : Z.val ∈ complexifiedLieSubalgebra J.outerRealParabolic :=
      J.outerRealParabolic_complexification.symm ▸ Z.property
    exact ((mem_complexifiedLieSubalgebra_iff _ _).mp hz).2
  let Z' : p := ⟨(1 : ℂ) ⊗ₜ[ℝ] q Z.val, hZim⟩
  have hbr (v : g) : q ⁅(1 : ℂ) ⊗ₜ[ℝ] H₀, v⁆ = ⁅H₀, q v⁆ := by
    change complexificationPart Complex.imLm ⁅(1 : ℂ) ⊗ₜ[ℝ] H₀, v⁆ = _
    rw [← lie_skew ((1 : ℂ) ⊗ₜ[ℝ] H₀) v, map_neg, complexificationPart_lie_one_tmul, lie_skew]
  have hqU : q U.val = -⁅H₀, q Z.val⁆ := by
    have h := congrArg (fun v : p ↦ q v.val) hZ
    change q ⁅J.ordinaryGrading.val, Z.val⁆ = q (((1 : ℂ) ⊗ₜ[ℝ] Y.val) - U.val) at h
    have hY : q ((1 : ℂ) ⊗ₜ[ℝ] Y.val) = 0 := by simp [q, complexificationPart_tmul]
    rw [hH₀, hbr, map_sub, hY, zero_sub] at h
    rw [h, neg_neg]
  have hUim : ⁅H₀, q U.val⁆ = 0 := by
    have h := (hcent _).mpr U.property
    rw [hH₀] at h
    have he := congrArg q h
    rw [hbr, map_zero] at he
    exact he
  have hAZ : (A Z').val = -((1 : ℂ) ⊗ₜ[ℝ] q U.val) := by
    change ⁅J.ordinaryGrading.val, (1 : ℂ) ⊗ₜ[ℝ] q Z.val⁆ = _
    rw [hH₀, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hqU, TensorProduct.tmul_neg, neg_neg]
  have hAZL : (A Z').val ∈ l := by
    have h0 : ⁅J.ordinaryGrading.val, (1 : ℂ) ⊗ₜ[ℝ] q U.val⁆ = 0 := by
      rw [hH₀, LieAlgebra.ExtendScalars.bracket_tmul, hUim, TensorProduct.tmul_zero]
    rw [hAZ]
    exact (hcent _).mp ((lie_neg J.ordinaryGrading.val
      ((1 : ℂ) ⊗ₜ[ℝ] q U.val)).trans (neg_eq_zero.mpr h0))
  have hz : A Z' = 0 := by
    have he : i (⟨(A Z').val, hAZL⟩ : l) = A Z' := rfl
    have h := J.outer_retraction (⟨(A Z').val, hAZL⟩ : l)
    rw [he, hπA] at h
    exact Subtype.ext (congrArg (fun w : l ↦ w.val) h.symm)
  have hz' : complexificationPart Complex.reLm (-((1 : ℂ) ⊗ₜ[ℝ] q U.val)) =
      complexificationPart Complex.reLm (0 : g) :=
    congrArg (complexificationPart Complex.reLm) (hAZ.symm.trans (congrArg Subtype.val hz))
  have hU0 : q U.val = 0 := by
    simpa only [map_neg, map_zero, complexificationPart_tmul,
      show Complex.reLm 1 = 1 from rfl, one_smul, neg_eq_zero] using hz'
  exact ⟨complexificationPart Complex.reLm U.val, by
    have h := complexification_eq_parts U.val
    change U.val = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm U.val +
      Complex.I ⊗ₜ[ℝ] q U.val at h
    simpa only [hU0, TensorProduct.tmul_zero, add_zero] using h⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
