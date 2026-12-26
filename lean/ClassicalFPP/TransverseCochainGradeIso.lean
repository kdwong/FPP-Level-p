import ClassicalFPP.MixedCochainExtension
import ClassicalFPP.TransverseCochainKernel

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A section of the quotient identifies every transverse filtration quotient
with the corresponding mixed alternating cochains. -/
theorem transverseCochainGradeRestriction_bijective
    (L : Submodule ℂ W) (s : (W ⧸ L) →ₗ[ℂ] W) (hs : ∀ y, L.mkQ (s y) = y)
    (a c : ℕ) :
    Function.Bijective (transverseCochainGradeRestriction (V := V) L.subtype s a c L
      (fun x ↦ x.property)) := by
  refine ⟨transverseCochainGradeRestriction_injective L s hs a c, ?_⟩
  intro g
  let p : W →ₗ[ℂ] L := (LinearMap.id - s.comp L.mkQ).codRestrict L (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x - s (L.mkQ x)) = 0
    rw [map_sub, hs, sub_self])
  have hpi (x : L) : p (L.subtype x) = x := by
    apply Subtype.ext
    change (x : W) - s (L.mkQ x) = x
    have hx : L.mkQ (x : W) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr x.property
    rw [hx, map_zero, sub_zero]
  have hps (y : W ⧸ L) : p (s y) = 0 := by
    apply Subtype.ext
    change s y - s (L.mkQ (s y)) = 0
    rw [hs, sub_self]
  have hq (x : W) (hx : x ∈ L) : L.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr hx
  let f := mixedCochainExtension p L.mkQ a c g
  have hf : f ∈ transverseCochainFiltration L (a + c) c :=
    mixedCochainExtension_mem_filtration p L.mkQ a c L hq g
  refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
  change mixedCochainRestriction L.subtype s a c f = g
  exact mixedCochainRestriction_extension p L.mkQ a c L.subtype s
    hpi hps (fun x ↦ hq x x.property) hs g

end ClassicalFPP.LieCochain
