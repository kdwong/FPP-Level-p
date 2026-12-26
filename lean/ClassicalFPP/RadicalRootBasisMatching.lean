import ClassicalFPP.ComplexRootSpaceDeterminant
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.JointWeightBasisMatching
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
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
local notation "Roots" => Q.RadicalRoot

private theorem radical_eq_iSup_rootSpaces :
    Q.u.toSubmodule =
      ⨆ α : Roots, (rootSpace Q.C.h (α.1.1 : Q.C.h → ℂ)).toSubmodule := by
  simp only [ProperThetaStableParabolic.u, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    by_cases hzero : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
    · rw [hzero, LieSubmodule.bot_toSubmodule]
      exact bot_le
    · let aw : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨a, hzero⟩
      have hane : a ≠ 0 := by intro he; simp [he] at ha
      have hn : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
      let α : Q.C.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hn⟩
      exact le_iSup (fun k : Roots ↦ (rootSpace Q.C.h (k.1.1 : Q.C.h → ℂ)).toSubmodule) ⟨α, ha⟩
  · exact iSup_le fun α ↦ le_iSup_of_le (α.1.1 : Module.Dual ℂ Q.C.h)
      (le_iSup_of_le α.2 le_rfl)

/-- The full positive-degree roots index a basis of the actual nilradical,
with one vector in each root space. -/
theorem exists_radicalRootBasis :
    ∃ b : Module.Basis Roots ℂ Q.u,
      ∀ α : Roots, (b α : 𝔤) ∈ rootSpace Q.C.h (α.1.1 : Q.C.h → ℂ) :=
  exists_basis_of_complex_rootSpaces Q.C.h (fun α : Roots ↦ α.1)
    Subtype.val_injective Q.u.toSubmodule (radical_eq_iSup_rootSpaces (Q := Q))

private def compactCartanRadicalAction (H : D.h) : Module.End ℂ Q.u :=
  Q.radicalAction ⟨C.includeCompact H, Q.levi_le_parabolic (Q.cartan_le_levi (C.includeCompact H).property)⟩

private theorem compactCartanRadicalAction_coe (H : D.h) (v : Q.u) :
    (C.compactCartanRadicalAction H v : 𝔤) = ⁅(C.includeCompact H : 𝔤), (v : 𝔤)⁆ :=
  Q.radical_lie _ _

set_option maxHeartbeats 1200000 in
/-- Weight bases of the compact and noncompact summands of the nilradical
have a joint indexing by the distinct positive-degree full roots. The
bijection preserves their restrictions to the compact Cartan. -/
theorem exists_radicalRootEquiv_of_weightBases
    {I J : Type*} [Fintype I] [Fintype J]
    (bK : Module.Basis I ℂ K) (bT : Module.Basis J ℂ T)
    (μ : I → C.Weight) (ν : J → C.Weight)
    (hK : ∀ (i : I) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bK i : K) : Q.u) : 𝔤)⁆ =
        μ i H • (((bK i : K) : Q.u) : 𝔤))
    (hT : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((bT j : T) : Q.u) : 𝔤)⁆ =
        ν j H • (((bT j : T) : Q.u) : 𝔤)) :
    ∃ e : I ⊕ J ≃ Roots, ∀ t, C.root (e t).1 = Sum.elim μ ν t := by
  classical
  obtain ⟨bR, hbR⟩ := exists_radicalRootBasis (Q := Q)
  let b := (bK.prod bT).map Q.radicalCartanEquiv
  let d := C.compactCartanRadicalAction
  let ω (a : I ⊕ J) : D.h → ℂ := (Sum.elim μ ν a : C.Weight)
  let θ (α : Roots) : D.h → ℂ := C.root α.1
  have hb (a : I ⊕ J) (H : D.h) : d H (b a) = ω a H • b a := by
    apply Subtype.ext
    change (d H (b a) : 𝔤) = ω a H • (b a : 𝔤)
    rw [C.compactCartanRadicalAction_coe]
    cases a with
    | inl i =>
      have h : b (Sum.inl i) = ((bK i : K) : Q.u) := by
        simp [b, Module.Basis.prod_apply, Q.radicalCartanEquiv_apply]
      simpa only [h, ω, Sum.elim_inl] using hK i H
    | inr j =>
      have h : b (Sum.inr j) = ((bT j : T) : Q.u) := by
        simp [b, Module.Basis.prod_apply, Q.radicalCartanEquiv_apply]
      simpa only [h, ω, Sum.elim_inr] using hT j H
  have hR (α : Roots) (H : D.h) : d H (bR α) = θ α H • bR α := by
    apply Subtype.ext
    change (d H (bR α) : 𝔤) = θ α H • (bR α : 𝔤)
    rw [C.compactCartanRadicalAction_coe]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hbR α) (C.includeCompact H)
  obtain ⟨e, he⟩ := exists_equiv_of_simultaneousEigenbases d b bR ω θ hb hR
  exact ⟨e, fun a ↦ DFunLike.coe_injective (he a)⟩

end ClassicalFPP.BottomLayerCartan

