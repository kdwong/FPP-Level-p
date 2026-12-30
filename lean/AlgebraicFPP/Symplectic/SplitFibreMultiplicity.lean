import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitPlaneBlock
import AlgebraicFPP.Symplectic.SplitCartanAssembly
import AlgebraicFPP.Symplectic.SiegelBlockCartan
import AlgebraicFPP.UnitaryBlockSpectrum

/-! A single block with prescribed exponent multiplicities determines its real fine Cartan. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionFour.RealFineSupport
open SectionSix SectionFive.SiegelBlocks

variable {n : ℕ} (c v : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

theorem signed_at_content (b : UnitaryBlock) (hb : b.IsValid) (δ : ℝ)
    (hc : b.content = a + δ)
    (hs : BlockSpectrum (fun i ↦ |c i|) (fun i ↦ (signedPair c v i).2) b δ) :
    (atContent a ha b hb).signedBlocks =
      (Finset.univ.filter fun i ↦ |c i| = a).val.map (signedPair c v) := by
  apply Multiset.ext.mpr
  intro z
  let g (y : ℝ) : ℕ := if z = (a,a + y) then 1 else 0
  have h := hs g
  rw [hc,add_sub_cancel_right,← Finset.sum_filter] at h
  have he : b.topSize - b.bottomSize + (b.bottomSize - b.topSize) =
      if b.topSize = b.bottomSize then 0 else 1 := by
    have h₀ := hb.2.1
    split at h₀ <;> split_ifs <;> omega
  have hs₀ : ((atContent a ha b hb).single.map (fun x ↦ (|x|,|x|))).count z =
      if b.topSize = b.bottomSize then 0 else g 0 := by
    simp only [atContent,Multiset.map_add,Multiset.map_replicate,abs_neg,abs_of_pos ha,
      ← Multiset.replicate_add,he]
    split
    · simp
    · by_cases hz : z = (a,a)
      · subst z; simp [g, Multiset.count_singleton]
      · simp [g, hz, Ne.symm hz, Multiset.count_singleton]
  rw [signedBlocks,Multiset.count_add,Multiset.count_add,hs₀,
    count_map (Finset.univ.filter (fun i ↦ |c i| = a)) (signedPair c v) z]
  have hpair :
      (∑ i ∈ Finset.univ.filter (fun i ↦ |c i| = a),
        if z = signedPair c v i then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ |c i| = a), g ((signedPair c v i).2 - |c i|) := by
    apply Finset.sum_congr rfl
    intro i hi
    have ha' := (Finset.mem_filter.mp hi).2
    have hi' : (a,a + ((signedPair c v i).2 - |c i|)) = signedPair c v i := by
      apply Prod.ext ha'.symm
      dsimp only
      rw [ha']
      ring
    rw [show g ((signedPair c v i).2 - |c i|) =
        (if z = (a,a + ((signedPair c v i).2 - |c i|)) then 1 else 0) from rfl,hi']
  rw [hpair,h,Finset.sum_add_distrib]
  simp only [atContent,Multiset.map_map,Function.comp_def,count_map,g,sub_eq_add_neg]
  ac_rfl

end ClassicalFPP.SectionFour.RealFineSupport
