import ClassicalFPP.InjectiveExtConnectingFormula
import ClassicalFPP.InjectiveExtZero
import ClassicalFPP.InjectiveHomCochainExact
import Mathlib.Algebra.Homology.ConcreteCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] {Y : C}
  (I : InjectiveResolution Y) (S : ShortComplex C) (hS : S.ShortExact)

local notation "K₁" => injectiveExtCochains (R := ℤ) I S.X₁
local notation "K₃" => injectiveExtCochains (R := ℤ) I S.X₃
local notation "h" => injectiveHomCochainFunctor_map_shortExact ℤ I S hS

/-- The actual injective Hom--Ext isomorphism identifies the contravariant
cohomology connecting morphism with signed composition by the actual Ext class. -/
theorem injectiveHomologyIsoExt_connecting (n : ℕ) (η : (K₁).homology n) :
    (injectiveHomologyIsoExt (R := ℤ) I S.X₃ (n + 1)).hom
      (ShortComplex.ShortExact.δ (h) n (n + 1) rfl η) =
        ((n + 1 : ℕ) : ℤ).negOnePow •
          hS.extClass.comp ((injectiveHomologyIsoExt (R := ℤ) I S.X₁ n).hom η) (by omega) := by
  obtain ⟨ζ, rfl⟩ := (ModuleCat.epi_iff_surjective ((K₁).homologyπ n)).mp inferInstance η
  let z := (K₁).iCycles n ζ
  have hz : z ≫ I.cocomplex.d n (n + 1) = 0 :=
    congrArg (fun a ↦ a ζ) ((K₁).iCycles_d n (n + 1))
  letI := hS.epi_g
  letI := hS.mono_f
  letI := I.injective n
  let y := Injective.factorThru z S.f
  have hy : S.f ≫ y = z := Injective.comp_factorThru z S.f
  have hdy : S.f ≫ (y ≫ I.cocomplex.d n (n + 1)) = 0 := by
    rw [← Category.assoc, hy, hz]
  obtain ⟨x, hxy⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
    (y ≫ I.cocomplex.d n (n + 1)) hdy
  change S.g ≫ x = y ≫ I.cocomplex.d n (n + 1) at hxy
  have hx : x ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
    apply (cancel_epi S.g).mp
    rw [← Category.assoc, hxy, Category.assoc, HomologicalComplex.d_comp_d]
    simp only [comp_zero]
  let θ := (K₃).cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hx
  have hζ : (K₁).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz = ζ := by
    apply (ModuleCat.mono_iff_injective ((K₁).iCycles n)).mp inferInstance
    exact (K₁).i_cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz
  have hd := (h).δ_apply n (n + 1) rfl z hz y hy x hxy
    (n + 2) (CochainComplex.next ℕ (n + 1))
  have hd' : ShortComplex.ShortExact.δ (h) n (n + 1) rfl ((K₁).homologyπ n ζ) =
      (K₃).homologyπ (n + 1) θ := by
    change ShortComplex.ShortExact.δ (h) n (n + 1) rfl
      ((K₁).homologyπ n ((K₁).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz)) =
        (K₃).homologyπ (n + 1) θ at hd
    erw [hζ] at hd
    exact hd
  have hz' := injectiveHomologyIsoExt_apply_cycle I S.X₁ n ζ z rfl hz
  have hx' := injectiveHomologyIsoExt_apply_cycle I S.X₃ (n + 1) θ x
    ((K₃).i_cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hx) hx
  rw [hd', hx', hz']
  exact injectiveExt_extClass_comp I S hS n z hz y hy x hx hxy

end ClassicalFPP
