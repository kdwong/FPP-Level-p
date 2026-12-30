import AlgebraicFPP.RetainedPairing
import AlgebraicFPP.RestrictDifferences

/-! Restriction of the fine infinitesimal parameter to the integral tails. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)

local notation "e" => tailCoordinates (ε := ε) (δ := δ)
  (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ)
local notation "c" => integralContents α β ε δ
local notation "S" => sites α β ε δ
local notation "s" => retainedRank β (zeroLength α) ε δ
local notation "κ" => (((ε : ℝ) + δ) / 2)

include hα hβ in
private theorem compact_site (j : Fin a ⊕ Fin b) :
    ∃ B ∈ (S), (c) (.inl j) = content (S) κ B ∧
      (Sum.inl j ∈ Set.range (e) ↔ B ∈ retainedSites α β ε δ) := by
  rcases j with i | i
  · have hm : site α ε i ∈ (S) := site_mem_sites α β i
    refine ⟨site α ε i, hm, ?_, ?_⟩
    · change rowContent α β ε δ 0 i = _
      rw [rowContent, sub_zero]
    rw [retainedSites, Multiset.mem_filter, and_iff_right hm]
    constructor
    · rintro ⟨((j | j) | z), h⟩
      · change Sum.inl (Sum.inl (tailIndex (SectionFive.zeroLength_le α) j)) =
          (Sum.inl (Sum.inl i) : FullIndex a b ε δ) at h
        have hji := Sum.inl.inj (Sum.inl.inj h)
        subst i
        have hz : α (tailIndex (SectionFive.zeroLength_le α) j) = 0 :=
          (SectionFive.zero_iff_tail hα _).mpr (Nat.le_add_right _ _)
        rw [site, hz]
        change 0 + 2 * (a - (a - zeroLength α + j.val + 1)) + ε < _
        have hj : j.val < zeroLength α := j.isLt
        have := SectionFive.zeroLength_le α
        omega
      · simp [tailCoordinates] at h
      · simp [tailCoordinates] at h
    intro h
    have ht : a - zeroLength α ≤ i.val := by unfold site at h; omega
    refine ⟨.inl (.inl ⟨i.val - (a - zeroLength α), by change _ < zeroLength α; omega⟩), ?_⟩
    apply congrArg Sum.inl
    apply congrArg Sum.inl
    exact Fin.ext (by change a - zeroLength α + (i.val - (a - zeroLength α)) = i.val; omega)
  · have hm : site β δ i ∈ (S) := by rw [sites_swap]; exact site_mem_sites β α i
    refine ⟨site β δ i, hm, ?_, ?_⟩
    · change rowContent β α δ ε 0 i = _
      rw [rowContent_swap, sub_zero]
    rw [retainedSites, Multiset.mem_filter, and_iff_right hm, retained_iff_tail hβ]
    constructor
    · rintro ⟨((j | j) | z), h⟩
      · simp [tailCoordinates] at h
      · change Sum.inl (Sum.inr (tailIndex (retained_le β (zeroLength α) ε δ) j)) =
          (Sum.inl (Sum.inr i) : FullIndex a b ε δ) at h
        have hji := Sum.inr.inj (Sum.inl.inj h)
        subst i
        exact Nat.le_add_right _ _
      · simp [tailCoordinates] at h
    intro h
    refine ⟨.inl (.inr ⟨i.val - (b - (s)), by change _ < (s); omega⟩), ?_⟩
    apply congrArg Sum.inl
    apply congrArg Sum.inr
    exact Fin.ext (by change b - (s) + (i.val - (b - (s))) = i.val; omega)

include hα hβ hdim in
theorem retained_complete (i : FullIndex (zeroLength α) (s) ε δ) (j : FullIndex a b ε δ)
    (he : (c) j = (c) ((e) i)) : j ∈ Set.range (e) := by
  rcases j with j | z
  · rcases i with i | z
    · obtain ⟨B,hB,h₁,r₁⟩ := compact_site (ε := ε) (δ := δ) hα hβ j
      obtain ⟨T,hT,h₂,r₂⟩ := compact_site (ε := ε) (δ := δ) hα hβ
        (Sum.map (tailIndex (SectionFive.zeroLength_le α)) (tailIndex (retained_le β (zeroLength α) ε δ)) i)
      exact r₁.mpr ((complete_content_blocks hα hβ hdim hB hT
        (h₁.symm.trans (he.trans h₂))).mpr (r₂.mp ⟨.inl i,rfl⟩))
    · exact retained_of_zero hα hβ hdim _ he
  exact ⟨.inr z,rfl⟩

include hα in
/-- The symmetry is imposed on the original contents. There is no
assignment of pairs, no ordering of the split exponents and no
choice of a sign on a zero exponent among the hypotheses. -/
theorem retained_spectrum_of_symmetry (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (v : FullIndex a b ε δ → ℝ)
    (hs : SymmetricDifferences (c) (fun j ↦ v j - (c) j))
    (hz : ε = δ → 2 * (s) + δ < 2 * zeroLength α + ε →
      ∃ j, (c) j = 0 ∧ v j = 0) :
    ∃ ν, RetainedSpectrum α β ε δ (retainedDatum hβ hdim ν) v := by
  apply (retained_spectrum_iff hα hβ hε hδ hdim v).mpr
  refine ⟨hs.restrict (e) (retained_complete hα hβ hdim), ?_⟩
  intro hpar hd
  obtain ⟨j,hj,hv⟩ := hz (by omega) (by omega)
  obtain ⟨i,rfl⟩ := retained_of_zero hα hβ hdim j hj
  exact ⟨i,hj,hv⟩

end ClassicalFPP.SectionSix
