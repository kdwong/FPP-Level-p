import ClassicalFPP.ProjectiveExtConnectingFormula
import ClassicalFPP.ProjectiveExtZero
import ClassicalFPP.ProjectiveHomCochainExact
import Mathlib.Algebra.Homology.ConcreteCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] {X : C}
  (P : ProjectiveResolution X) (S : ShortComplex C) (hS : S.ShortExact)

local notation "K₁" => P.complex.linearYonedaObj ℤ S.X₁
local notation "K₃" => P.complex.linearYonedaObj ℤ S.X₃
local notation "h" => projectiveHomCochainFunctor_map_shortExact ℤ P.complex P.projective S hS

/-- Under the actual Hom--Ext isomorphism, the cohomology connecting
morphism is the signed native covariant Ext operation, on every class. -/
theorem projectiveHomologyIsoExt_connecting (n : ℕ) (η : (K₃).homology n) :
    (projectiveHomologyIsoExt (R := ℤ) P S.X₁ (n + 1)).hom
      (ShortComplex.ShortExact.δ (h) n (n + 1) rfl η) =
        ((n + 1 : ℕ) : ℤ).negOnePow •
          (((projectiveHomologyIsoExt (R := ℤ) P S.X₃ n).hom η).comp hS.extClass rfl) := by
  obtain ⟨ζ, rfl⟩ := (ModuleCat.epi_iff_surjective ((K₃).homologyπ n)).mp inferInstance η
  let z := (K₃).iCycles n ζ
  have hz : P.complex.d (n + 1) n ≫ z = 0 :=
    congrArg (fun a ↦ a ζ) ((K₃).iCycles_d n (n + 1))
  letI := hS.epi_g
  letI := hS.mono_f
  letI := P.projective n
  let y := Projective.factorThru z S.g
  have hy : y ≫ S.g = z := Projective.factorThru_comp z S.g
  have hdy : (P.complex.d (n + 1) n ≫ y) ≫ S.g = 0 := by
    rw [Category.assoc, hy, hz]
  obtain ⟨x, hxy⟩ := KernelFork.IsLimit.lift' hS.fIsKernel
    (P.complex.d (n + 1) n ≫ y) hdy
  change x ≫ S.f = P.complex.d (n + 1) n ≫ y at hxy
  have hx : P.complex.d (n + 2) (n + 1) ≫ x = 0 := by
    apply (cancel_mono S.f).mp
    rw [Category.assoc, hxy, ← Category.assoc, HomologicalComplex.d_comp_d]
    simp only [zero_comp]
  let θ := (K₁).cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hx
  have hζ : (K₃).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz = ζ := by
    apply (ModuleCat.mono_iff_injective ((K₃).iCycles n)).mp inferInstance
    exact (K₃).i_cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz
  have hd := (h).δ_apply n (n + 1) rfl z hz y hy x hxy
    (n + 2) (CochainComplex.next ℕ (n + 1))
  have hd' : ShortComplex.ShortExact.δ (h) n (n + 1) rfl ((K₃).homologyπ n ζ) =
      (K₁).homologyπ (n + 1) θ := by
    change ShortComplex.ShortExact.δ (h) n (n + 1) rfl
      ((K₃).homologyπ n ((K₃).cyclesMk z (n + 1) (CochainComplex.next ℕ n) hz)) =
        (K₁).homologyπ (n + 1) θ at hd
    erw [hζ] at hd
    exact hd
  have hz' := projectiveHomologyIsoExt_apply_cycle P S.X₃ n ζ z rfl hz
  have hx' := projectiveHomologyIsoExt_apply_cycle P S.X₁ (n + 1) θ x
    ((K₁).i_cyclesMk x (n + 2) (CochainComplex.next ℕ (n + 1)) hx) hx
  rw [hd', hx', hz']
  have he := projectiveExt_comp_extClass P S hS n z hz y hy x hx hxy
  have hs := congrArg (fun e ↦ ((n + 1 : ℕ) : ℤ).negOnePow • e) he
  simp only [smul_smul, Int.units_mul_self, one_smul] at hs
  exact hs.symm

end ClassicalFPP
