import ClassicalFPP.CohomologicalBottomLayerMap
import ClassicalFPP.CompactGrading
import ClassicalFPP.LowestWeightCentralCharacter
import ClassicalFPP.ParabolicCentralProjection
import ClassicalFPP.SpectralPartEigenbasis

noncomputable section

open ClassicalFPP.LieCochain Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "P₊" => Q.q.comap P.k.incl
local notation "P₋" => Q.oppositeParabolic.comap P.k.incl
local notation "N" => Q.u.comap P.k.incl
local notation "O" => Q.oppositeRadical.comap P.k.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ (U K)
local notation "ZL" => Subalgebra.center ℂ (U (L))
local notation "π" => Q.compactEnvelopingProjection

private theorem oppositeCompactParabolic_grading :
    (P₋).toSubmodule = ⨆ z ∈ {z : ℂ | z.re ≤ 0}, Q.compactGradingAction.eigenspace z := by
  have h : Q.oppositeParabolic.toSubmodule = Q.gradingPart {z : ℂ | z.re ≤ 0} := by
    change Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule = _
    rw [Q.levi_eq_gradingPart, Q.oppositeRadical_eq_gradingPart]
    have hs : {z : ℂ | z.re = 0} ∪ {z : ℂ | z.re < 0} = {z : ℂ | z.re ≤ 0} := by
      ext z
      change z.re = 0 ∨ z.re < 0 ↔ z.re ≤ 0
      exact or_comm.trans le_iff_lt_or_eq.symm
    rw [← hs]
    exact Eq.symm iSup_union
  change Q.oppositeParabolic.toSubmodule.comap P.k.incl.toLinearMap = _
  rw [h, ← Q.compactGradingPart_eq_comap]

local notation "I₊" => Submodule.span ℂ {v : U K | ∃ (x : N) (w : U K), v = ι (x : K) * w}

private theorem compactCenter_mem_levi_sup_radical (z : Z) :
    z.val ∈ (inc (L).incl).toLinearMap.range ⊔ (I₊) := by
  obtain ⟨I, b, d, hb⟩ := exists_eigenbasis_of_spectral_part Q.compactGradingAction
    {z : ℂ | 0 < z.re} (N).toSubmodule Q.compactRadicalSubspace_eq_gradingPart
  obtain ⟨J, c, e, hc⟩ := exists_eigenbasis_of_spectral_part Q.compactGradingAction
    {z : ℂ | z.re ≤ 0} (P₋).toSubmodule Q.oppositeCompactParabolic_grading
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  exact ParabolicPBW.central_mem_levi_sup_positive_of_weighted_bases (N) (P₋) (L)
    Q.isCompl_compactRadical_oppositeParabolic b c Q.compactGradingElement d e
    (fun i ↦ (hb i).2) (fun j ↦ (hc j).2) (fun j ↦ (hc j).1)
    (fun j hj ↦ by
      change (c j : K) ∈ Q.compactLeviSubspace
      rw [Q.compactLeviSubspace_eq_gradingPart]
      exact Submodule.mem_iSup_of_mem (e j)
        (Submodule.mem_iSup_of_mem hj (Module.End.mem_eigenspace_iff.mpr (hc j).2))) z

private theorem compactParabolic_opp_compl :
    IsCompl (P₊).toSubmodule (O).toSubmodule := by
  refine ⟨disjoint_iff.mpr (le_antisymm ?_ bot_le),
    codisjoint_iff.mpr ?_⟩
  · intro x hx
    have h : (x : 𝔤) ∈ Q.q.toSubmodule ⊓ Q.oppositeRadical.toSubmodule := hx
    rw [Q.isCompl_parabolic_oppositeRadical.disjoint.eq_bot] at h
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp h))
  · rw [sup_comm]
    exact Q.compactParabolic_sup_opposite_eq_top

private theorem compactProjection_kills_radical {v : U K} (hv : v ∈ I₊) : π v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, w, rfl⟩
    let y : P₊ := ⟨x.val, Q.radical_le_parabolic x.property⟩
    have hy : Q.compactParabolicProjection y = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change (Q.projection (compactIntersectionIncl (P := P) Q.q y) : 𝔤) = 0
      exact congrArg (fun a : Q.l ↦ (a : 𝔤)) ((Q.projection_kernel
        (compactIntersectionIncl (P := P) Q.q y)).mpr x.property)
    have h := ParabolicPBW.projection_left Q.compactParabolic_opp_compl
      Q.compactParabolicProjection (ι y) w
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      hy, map_zero, zero_mul] at h
    exact h
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro t a _ ha
    rw [map_smul, ha, smul_zero]

private theorem compactLevi_le_parabolic : (L) ≤ (P₊) :=
  fun _ hx ↦ Q.levi_le_parabolic hx

private theorem compactProjection_levis (x : L) :
    Q.compactParabolicProjection
      (LieSubalgebra.inclusion Q.compactLevi_le_parabolic x : P₊) = x := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : Q.l ↦ (a : 𝔤))
    (Q.projection_levis (compactIntersectionIncl (P := P) Q.l x))

private theorem compactProjection_left_levi (a : U (L)) (w : U K) :
    π (inc (L).incl a * w) = a * π w := by
  let j : L →ₗ⁅ℂ⁆ P₊ := LieSubalgebra.inclusion Q.compactLevi_le_parabolic
  have hi : (inc (P₊).incl).comp (inc j) = inc (L).incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ
      Q.compactLevi_le_parabolic
  have hr : (inc Q.compactParabolicProjection).comp (inc j) = AlgHom.id ℂ (U (L)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change inc Q.compactParabolicProjection (inc j (ι x)) = ι x
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact congrArg (fun y : L ↦ ι y) (Q.compactProjection_levis x)
  have h := ParabolicPBW.projection_left Q.compactParabolic_opp_compl
    Q.compactParabolicProjection (inc j a) w
  change π (inc (P₊).incl (inc j a) * w) = inc Q.compactParabolicProjection (inc j a) * π w at h
  have hi' : inc (P₊).incl (inc j a) = inc (L).incl a := DFunLike.congr_fun hi a
  have hr' : inc Q.compactParabolicProjection (inc j a) = a := DFunLike.congr_fun hr a
  rw [hi', hr'] at h
  exact h

private theorem compactProjection_congruence (z : Z) :
    z.val - inc (L).incl (π z.val) ∈ I₊ := by
  obtain ⟨_, ⟨u, rfl⟩, v, hv, hz⟩ := Submodule.mem_sup.mp (Q.compactCenter_mem_levi_sup_radical z)
  change inc (L).incl u + v = z.val at hz
  have he : π (inc (L).incl u) = u := by
    have h := Q.compactProjection_left_levi u 1
    have hOne : π 1 = 1 := ParabolicPBW.projection_one Q.compactParabolic_opp_compl _
    simpa only [hOne, mul_one] using h
  have hu : π z.val = u := by
    rw [← hz, map_add, he, Q.compactProjection_kills_radical hv, add_zero]
  rw [hu, ← hz, add_sub_cancel_left]
  exact hv

private theorem compactProjection_central (z : Z) : π z.val ∈ ZL := by
  apply (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ (L)).mpr
  intro x
  have left := Q.compactProjection_left_levi (ι x) z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] at left
  change π (ι (x : K) * z.val) = ι x * π z.val at left
  have right := ParabolicPBW.projection_right_levi Q.compactParabolic_opp_compl
    Q.compactParabolicProjection Q.compactLevi_le_parabolic
    (Q.compactProjection_levis) (fun y w ↦
      Q.lie_mem_oppositeRadical (compactIntersectionIncl (P := P) Q.l y)
        (compactIntersectionIncl (P := P) Q.oppositeRadical w)) x z.val
  change π (z.val * ι (x : K)) = π z.val * ι x at right
  rw [Ring.lie_def, ← left, ← right, Subalgebra.mem_center_iff.mp z.property (ι (x : K)), sub_self]

/-- The compact central projection appropriate to the cohomology of the
positive compact nilradical. -/
def compactInvariantCentralProjection (z : Z) : ZL :=
  envelopingAntipodeCenter ⟨π (envelopingAntipodeCenter z).val,
    Q.compactProjection_central (envelopingAntipodeCenter z)⟩

/-- A compact central element and its projected compact Levi element
have the same image modulo the left ideal of the positive compact nilradical. -/
theorem sub_compactInvariantCentralProjection_mem (z : Z) :
    z.val - inc (L).incl (Q.compactInvariantCentralProjection z).val ∈
      Submodule.span ℂ {v : U K | ∃ (x : N) (w : U K), v = w * ι (x : K)} := by
  have h := envelopingAntipode_mem_right_nilpotent (N)
    (Q.compactProjection_congruence (envelopingAntipodeCenter z))
  change envelopingAntipode (envelopingAntipode z.val -
    inc (L).incl (π (envelopingAntipodeCenter z).val)) ∈ _ at h
  rw [map_sub, envelopingAntipode_involutive, envelopingAntipode_natural] at h
  exact h

end ClassicalFPP.ProperThetaStableParabolic
