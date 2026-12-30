import AlgebraicFPP.Symplectic.SplitPlaneBlock
import AlgebraicFPP.Symplectic.SplitCartanAssembly
import ClassicalFPP.SectionFourContentLevelProductAxes
import ClassicalFPP.SectionFourOriginalEigenCoordinates

/-! Identification of the restored ambient fibre with the plane parameter. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealFineSupport

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "axes" => contentLocalProductAxes c a ha

private theorem signedPair_axis (v : Fin n → ℂ) (i : Fin (p + q)) :
    signedPair c (fun k ↦ (v k).re) ((axes).symm (.inl i)) =
      (a, ((compactFactorSigns p q i : ℂ) * v ((axes).symm (.inl i))).re) := by
  have hi : c ((axes).symm (.inl i)) = compactFactorSignedLevel p q a i :=
    congrFun (contentLocalProductAxes_factor_grading c a ha) i
  unfold signedPair
  rw [hi]
  cases h : finSumFinEquiv.symm i <;>
    simp [compactFactorSigns,compactFactorSignedLevel,h,ha,ha.le,abs_of_pos ha,not_lt.mpr ha.le]

/-- Indexing the fibre in an arbitrary order preserves every occurrence
of a signed entry, also when several entries agree. -/
theorem signedPair_reindex (v : Fin n → ℂ) (π : Equiv.Perm (Fin (p + q))) :
    (Finset.univ.filter fun i ↦ |c i| = a).val.map (signedPair c (fun i ↦ (v i).re)) =
      Finset.univ.val.map (fun i ↦
        (a, ((compactFactorSigns p q (π i) : ℂ) * v ((axes).symm (.inl (π i)))).re)) := by
  let e := π.trans (contentLocalFactorAxes c a ha)
  rw [← Finset.univ_val_map_subtype_restrict]
  conv_lhs => rw [← Multiset.map_univ_val_equiv e,Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  change signedPair c (fun k ↦ (v k).re) (contentLocalFactorAxes c a ha (π i)).val =
    (a, ((compactFactorSigns p q (π i) : ℂ) * v ((axes).symm (.inl (π i)))).re)
  rw [← contentLocalProductAxes_inl,signedPair_axis]

theorem signedPair_fibre (v : Fin n → ℂ) (row : Fin (p + q) → ℝ)
    (π : Equiv.Perm (Fin (p + q))) (δ : ℝ)
    (he : ∀ i, (compactFactorSigns p q (π i) : ℂ) * v ((axes).symm (.inl (π i))) =
      ((row i - δ : ℝ) : ℂ)) :
    (Finset.univ.filter fun i ↦ |c i| = a).val.map (signedPair c (fun i ↦ (v i).re)) =
      (List.ofFn row : Multiset ℝ).map (fun t ↦ (a,t-δ)) := by
  let e := π.trans (contentLocalFactorAxes c a ha)
  rw [← Finset.univ_val_map_subtype_restrict,← Fin.univ_val_map,Multiset.map_map]
  conv_lhs => rw [← Multiset.map_univ_val_equiv e,Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  change signedPair c (fun k ↦ (v k).re) (contentLocalFactorAxes c a ha (π i)).val = (a,row i - δ)
  rw [← contentLocalProductAxes_inl, signedPair_axis,he,Complex.ofReal_re]

/-- The unitary group on the two rows of a raw content has a single
block. Its inducing exponents and the longer row give the real fine
parameters on that entire fibre. -/
theorem fibre_of_unitary_block
    (v : Fin n → ℂ) (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (k : Fin d.length) (hl : d.length = 1) (δ : ℝ) (hc : (d.block k).content = a + δ)
    (row : Fin (p + q) → ℝ) (hrow : (List.ofFn row).Perm d.signedCoordinateList)
    (π : Equiv.Perm (Fin (p + q)))
    (he : ∀ i, (compactFactorSigns p q (π i) : ℂ) * v ((axes).symm (.inl (π i))) =
      ((row i - δ : ℝ) : ℂ)) :
    ∃ f, RealizesFibre c (fun i ↦ (v i).re) a f := by
  refine ⟨atContent a ha (d.block k) (hd.1 k),rfl,?_,?_⟩
  · obtain ⟨ht,hb⟩ := single_datum_sizes d hd k hl
    rw [atContent_compact,ht,hb,compact_fibre c a ha]
    rfl
  · rw [atContent_signed a ha _ _ δ hc, signedPair_fibre c a ha v row π δ he,
      Multiset.coe_eq_coe.mpr hrow,single_datum_list d k hl]

end ClassicalFPP.SectionFour.RealFineSupport
