import ClassicalFPP.ProjectiveSequenceExtFormula
import ClassicalFPP.ProjectiveExtZero
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Applying Hom into a fixed object to a short complex of chain complexes,
with the established contravariant cochain maps. -/
def chainHomShortComplex (K : ShortComplex (ChainComplex C ℕ)) (Y : C) :
    ShortComplex (CochainComplex (ModuleCat.{v} ℤ) ℕ) :=
  ShortComplex.mk (linearYonedaObjPrecomp (R := ℤ) K.g Y)
    (linearYonedaObjPrecomp (R := ℤ) K.f Y) (by
      apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change K.f.f n ≫ (K.g.f n ≫ f) = 0
      have hz : K.f.f n ≫ K.g.f n = 0 := congrArg (fun a ↦ a.f n) K.zero
      rw [← Category.assoc, hz, Limits.zero_comp])

variable [HasExt.{v} C] {Y : C}
  (S : ShortComplex C) (hS : S.ShortExact)
  (R₁ : ProjectiveResolution S.X₁) (R₂ : ProjectiveResolution S.X₂)
  (R₃ : ProjectiveResolution S.X₃)
  (a : ProjectiveResolution.Hom R₁ R₂ S.f)
  (b : ProjectiveResolution.Hom R₂ R₃ S.g)
  (hz : a.hom ≫ b.hom = 0)

local notation "A" => chainHomShortComplex (ShortComplex.mk a.hom b.hom hz) Y
local notation "K₁" => R₃.complex.linearYonedaObj ℤ Y
local notation "K₃" => R₁.complex.linearYonedaObj ℤ Y

/-- The actual Hom--Ext isomorphisms send the connecting morphism of a
short exact sequence of projective resolutions to native first-variable
Ext composition, with no additional degree scalar. -/
theorem projectiveSequenceHomologyIsoExt_connecting
    (hR : (ShortComplex.mk a.hom b.hom hz).ShortExact)
    (hA : (A).ShortExact) (n : ℕ) (η : (K₃).homology n) :
    (projectiveHomologyIsoExt (R := ℤ) R₃ Y (n + 1)).hom
      (ShortComplex.ShortExact.δ hA n (n + 1) rfl η) =
        hS.extClass.comp ((projectiveHomologyIsoExt (R := ℤ) R₁ Y n).hom η) (by omega) := by
  obtain ⟨ζ, rfl⟩ := (ModuleCat.epi_iff_surjective ((K₃).homologyπ n)).mp inferInstance η
  let z := (K₃).iCycles n ζ
  have hzc : R₁.complex.d (n + 1) n ≫ z = 0 :=
    congrArg (fun f ↦ f ζ) ((K₃).iCycles_d n (n + 1))
  have hn := hA.map_of_exact (HomologicalComplex.eval (ModuleCat.{v} ℤ) (.up ℕ) n)
  obtain ⟨y, hy⟩ := hn.moduleCat_surjective_g z
  change a.hom.f n ≫ y = z at hy
  have hdy : a.hom.f (n + 1) ≫ (R₂.complex.d (n + 1) n ≫ y) = 0 := by
    rw [← Category.assoc, a.hom.comm, Category.assoc, hy, hzc]
  have hn' := hA.map_of_exact (HomologicalComplex.eval (ModuleCat.{v} ℤ) (.up ℕ) (n + 1))
  obtain ⟨x, hxy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hn'.exact
    (R₂.complex.d (n + 1) n ≫ y) hdy
  change b.hom.f (n + 1) ≫ x = R₂.complex.d (n + 1) n ≫ y at hxy
  have hxc : R₃.complex.d (n + 2) (n + 1) ≫ x = 0 := by
    have hn'' := hA.map_of_exact (HomologicalComplex.eval (ModuleCat.{v} ℤ) (.up ℕ) (n + 2))
    apply hn''.moduleCat_injective_f
    change b.hom.f (n + 2) ≫ (R₃.complex.d (n + 2) (n + 1) ≫ x) =
      b.hom.f (n + 2) ≫ 0
    rw [← Category.assoc, b.hom.comm, Category.assoc, hxy, ← Category.assoc,
      HomologicalComplex.d_comp_d, Limits.zero_comp, Limits.comp_zero]
  let θ := (K₁).cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hxc
  have hζ : (K₃).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hzc = ζ := by
    apply (ModuleCat.mono_iff_injective ((K₃).iCycles n)).mp inferInstance
    exact (K₃).i_cyclesMk z (n + 1) (CochainComplex.next ℕ n) hzc
  have hd := hA.δ_apply n (n + 1) rfl z hzc y hy x hxy
    (n + 2) (CochainComplex.next ℕ (n + 1))
  have hd' : ShortComplex.ShortExact.δ hA n (n + 1) rfl ((K₃).homologyπ n ζ) =
      (K₁).homologyπ (n + 1) θ := by
    change ShortComplex.ShortExact.δ hA n (n + 1) rfl
      ((K₃).homologyπ n ((K₃).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hzc)) =
        (K₁).homologyπ (n + 1) θ at hd
    erw [hζ] at hd
    exact hd
  have hz' := projectiveHomologyIsoExt_apply_cycle R₁ Y n ζ z rfl hzc
  have hx' := projectiveHomologyIsoExt_apply_cycle R₃ Y (n + 1) θ x
    ((K₁).i_cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hxc) hxc
  rw [hd', hx', hz']
  exact projectiveSequence_extClass_comp S hS R₁ R₂ R₃ a b hz hR n z hzc y hy x hxc hxy

end ClassicalFPP

