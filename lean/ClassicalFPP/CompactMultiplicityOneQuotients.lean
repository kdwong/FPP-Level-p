import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.PairKernels
import ClassicalFPP.SectionThreeRealization

noncomputable section

open CategoryTheory

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

theorem surjective_of_nonzero_of_irreducible
    {V W : Representations.{u} P} (f : V ⟶ W) (hW : W.IsIrreducible) (hf : f ≠ 0) :
    Function.Surjective (linearMap f) := by
  let _ := V.coaction
  let _ := W.coaction
  let R := linearImage f
  rcases hW.2 R.carrier R.stable with hb | ht
  · exfalso
    apply hf
    apply hom_ext
    apply LinearMap.ext
    intro v
    have hv : linearMap f v ∈ R.carrier :=
      TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩
    simpa only [hb, TauCeti.Subcomodule.mem_bot, linearMap_zero, LinearMap.zero_apply] using hv
  · intro w
    exact TauCeti.Comodule.Hom.mem_range.mp (ht.symm ▸ TauCeti.Subcomodule.mem_top w)

/-- Two irreducible quotients containing the same compact type of
multiplicity one in the original module are isomorphic. -/
theorem nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : Representations.{u} P}
    (q₁ : V ⟶ Y₁) (q₂ : V ⟶ Y₂)
    (hq₁ : Function.Surjective (linearMap q₁)) (hq₂ : Function.Surjective (linearMap q₂))
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (h₁ : letI := c; letI := Y₁.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₁.V, f.toLinearMap ≠ 0)
    (h₂ : letI := c; letI := Y₂.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₂.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    Nonempty (Y₁ ≅ Y₂) := by
  let _ := c
  let _ := V.coaction
  let _ := Y₁.coaction
  let _ := Y₂.coaction
  let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ A T V.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  obtain ⟨a, ha⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q₁)) hq₁ f₁
  have ha' (t : T) : linearMap q₁ (a t) = f₁ t :=
    DFunLike.congr_fun ha t
  obtain ⟨t, ht⟩ : ∃ t : T, f₁ t ≠ 0 := by
    by_contra! h
    exact hf₁ (LinearMap.ext h)
  have ha₀ : a ≠ 0 := by
    intro h
    apply ht
    have e := ha' t
    rw [h, TauCeti.Comodule.Hom.zero_apply, map_zero] at e
    exact e.symm
  let K := linearKernel q₁
  let _ := K.asGK.coaction
  let i := kernelInclusion q₁
  let r := i ≫ q₂
  have hkill : r = 0 := by
    by_contra hr
    have hrs := surjective_of_nonzero_of_irreducible r hY₂ hr
    obtain ⟨b₀, hb₀⟩ := RationalComodule.postcompose_surjective hred
      (toComoduleHom (morphism_intertwines r)) hrs f₂
    let b := (toComoduleHom (morphism_intertwines i)).comp b₀
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' a ha₀).mp hm b
    have hzb : b t = z • a t := (DFunLike.congr_fun hz t).symm
    have hkb : linearMap q₁ (b t) = 0 := by
      change linearMap (kernelInclusion q₁ ≫ q₁) (b₀ t) = 0
      have e := LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp q₁)) (b₀ t)
      simpa only [linearMap_zero, LinearMap.zero_apply] using e
    have hzt : z • f₁ t = 0 := by
      calc
        _ = z • linearMap q₁ (a t) := congrArg (fun x : Y₁.V ↦ z • x) (ha' t).symm
        _ = linearMap q₁ (z • a t) := (linearMap q₁).map_smul z (a t) |>.symm
        _ = linearMap q₁ (b t) := congrArg (linearMap q₁) hzb.symm
        _ = 0 := hkb
    have hz0 : z = 0 := (smul_eq_zero.mp hzt).resolve_right ht
    have hbot : b = 0 := hz.symm.trans (hz0.symm ▸ zero_smul ℂ a)
    apply hf₂
    apply LinearMap.ext
    intro w
    have hw : linearMap q₂ (b w) = f₂ w := DFunLike.congr_fun hb₀ w
    rw [hbot, TauCeti.Comodule.Hom.zero_apply, map_zero] at hw
    exact hw.symm
  have hker : LinearMap.ker (linearMap q₁) ≤ LinearMap.ker (linearMap q₂) := by
    intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp ((range_kernelInclusion q₁).symm ▸ hv)
    exact LinearMap.congr_fun (congrArg linearMap hkill) w
  let e := (linearMap q₁).quotKerEquivOfSurjective hq₁
  let l := ((LinearMap.ker (linearMap q₁)).liftQ (linearMap q₂) hker).comp e.symm.toLinearMap
  have hl : l.comp (linearMap q₁) = linearMap q₂ := by
    apply LinearMap.ext
    intro v
    change l (linearMap q₁ v) = linearMap q₂ v
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe, e,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  let f : Y₁ ⟶ Y₂ :=
    ofMap l (intertwines_of_comp_surjective (morphism_intertwines q₁) hq₁
      (hl ▸ morphism_intertwines q₂))
  have hfs : Function.Surjective (linearMap f) := by
    intro y
    obtain ⟨v, rfl⟩ := hq₂ y
    exact ⟨linearMap q₁ v, LinearMap.congr_fun hl v⟩
  have hf : f ≠ 0 := by
    let _ : Nontrivial Y₂.V := hY₂.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Y₂.V)
    obtain ⟨w, hw⟩ := hfs v
    intro he
    exact hv (hw.symm.trans (by rw [he, linearMap_zero, LinearMap.zero_apply]))
  exact ⟨SectionThree.irreduciblePairComparisonIso hY₁ hY₂ f hf⟩

end ClassicalFPP.Representations
