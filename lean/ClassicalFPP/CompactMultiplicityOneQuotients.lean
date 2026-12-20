import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.PairKernels
import ClassicalFPP.PairIrreducibleSubquotientOfVector
import ClassicalFPP.SectionThreeRealization

noncomputable section

open CategoryTheory

namespace ClassicalFPP.PairModule

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g}

theorem surjective_of_nonzero_of_irreducible
    {V W : PairModule.{u} P} (f : V ⟶ W) (hW : W.IsIrreducible) (hf : f ≠ 0) :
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
multiplicity one are isomorphic by a map commuting with both quotient maps. -/
theorem exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : PairModule.{u} P}
    (q₁ : V ⟶ Y₁) (q₂ : V ⟶ Y₂)
    (hq₁ : Function.Surjective (linearMap q₁)) (hq₂ : Function.Surjective (linearMap q₂))
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (h₁ : letI := c; letI := Y₁.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₁.V, f.toLinearMap ≠ 0)
    (h₂ : letI := c; letI := Y₂.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₂.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    ∃ e : Y₁ ≅ Y₂, q₁ ≫ e.hom = q₂ := by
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
  let _ := K.asPairModule.coaction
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
  exact ⟨SectionThree.irreduciblePairComparisonIso hY₁ hY₂ f hf, hom_ext hl⟩

/-- Two irreducible quotients retaining a compact type of multiplicity
one are isomorphic. -/
theorem nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : PairModule.{u} P}
    (q₁ : V ⟶ Y₁) (q₂ : V ⟶ Y₂)
    (hq₁ : Function.Surjective (linearMap q₁)) (hq₂ : Function.Surjective (linearMap q₂))
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (h₁ : letI := c; letI := Y₁.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₁.V, f.toLinearMap ≠ 0)
    (h₂ : letI := c; letI := Y₂.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Y₂.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := V.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T V.V) = 1) :
    Nonempty (Y₁ ≅ Y₂) := by
  obtain ⟨e, _⟩ := exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    q₁ q₂ hq₁ hq₂ hY₁ hY₂ hred c h₁ h₂ hm
  exact ⟨e⟩

/-- When a simple compact type occurs with multiplicity one, any two
irreducible subquotients containing that type are isomorphic. -/
theorem nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : PairModule.{u} P}
    (hA : RationalComodule.AlgebraicPointsSeparate A)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hsub₁ : SectionThree.IsPairSubquotient Y₁ V)
    (hsub₂ : SectionThree.IsPairSubquotient Y₂ V)
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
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
  obtain ⟨M₁, i₁, q₁, hi₁, hq₁⟩ := hsub₁
  obtain ⟨M₂, i₂, q₂, hi₂, hq₂⟩ := hsub₂
  let _ := M₁.coaction
  let _ := M₂.coaction
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  obtain ⟨a₁, ha₁⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q₁)) hq₁ f₁
  obtain ⟨a₂, ha₂⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines q₂)) hq₂ f₂
  have ha₁' (t : T) : linearMap q₁ (a₁ t) = f₁ t := DFunLike.congr_fun ha₁ t
  have ha₂' (t : T) : linearMap q₂ (a₂ t) = f₂ t := DFunLike.congr_fun ha₂ t
  obtain ⟨t, ht⟩ : ∃ t : T, f₁ t ≠ 0 := by
    by_contra! h
    exact hf₁ (LinearMap.ext h)
  have ht₀ : t ≠ 0 := fun e ↦ ht (e.symm ▸ map_zero f₁.toLinearMap)
  have ht₂ : f₂ t ≠ 0 := by
    intro e
    apply ht₀
    apply simple_hom_injective c Y₂.coaction hs f₂ hf₂
    exact e.trans (map_zero f₂.toLinearMap).symm
  let b₁ := (toComoduleHom (morphism_intertwines i₁)).comp a₁
  let b₂ := (toComoduleHom (morphism_intertwines i₂)).comp a₂
  have hb₁ : b₁ ≠ 0 := by
    intro e
    have h : linearMap i₁ (a₁ t) = 0 := by
      change b₁ t = 0
      rw [e, TauCeti.Comodule.Hom.zero_apply]
    have ha : a₁ t = 0 := hi₁ (h.trans (map_zero (linearMap i₁)).symm)
    exact ht ((ha₁' t).symm.trans ((congrArg (linearMap q₁) ha).trans (map_zero _)))
  have hb₂ : b₂ ≠ 0 := by
    intro e
    have h : linearMap i₂ (a₂ t) = 0 := by
      change b₂ t = 0
      rw [e, TauCeti.Comodule.Hom.zero_apply]
    have ha : a₂ t = 0 := hi₂ (h.trans (map_zero (linearMap i₂)).symm)
    exact ht₂ ((ha₂' t).symm.trans ((congrArg (linearMap q₂) ha).trans (map_zero _)))
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' b₁ hb₁).mp hm b₂
  have hz₀ : z ≠ 0 := fun e ↦ hb₂ (hz.symm.trans (e.symm ▸ zero_smul ℂ b₁))
  let x := b₁ t
  let v₁ := a₁ t
  let v₂ := z⁻¹ • a₂ t
  have hv₁ : linearMap i₁ v₁ = x := rfl
  have hv₂ : linearMap i₂ v₂ = x := by
    have h : z • x = linearMap i₂ (a₂ t) := DFunLike.congr_fun hz t
    calc
      _ = z⁻¹ • linearMap i₂ (a₂ t) := (linearMap i₂).map_smul _ _
      _ = z⁻¹ • (z • x) := congrArg (fun y : V.V ↦ z⁻¹ • y) h.symm
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hz₀, one_smul]
  have hqv₁ : linearMap q₁ v₁ ≠ 0 := fun e ↦ ht ((ha₁' t).symm.trans e)
  have hqv₂ : linearMap q₂ v₂ ≠ 0 := by
    have e : linearMap q₂ v₂ = z⁻¹ • f₂ t :=
      ((linearMap q₂).map_smul _ _).trans (congrArg (fun y : Y₂.V ↦ z⁻¹ • y) (ha₂' t))
    exact e.symm ▸ smul_ne_zero (inv_ne_zero hz₀) ht₂
  obtain ⟨N, i, v, hi, _, hmin⟩ := V.exists_stable_submodule_generated_by_vector hA x
  obtain ⟨k₁, _, hk₁⟩ := hmin M₁ i₁ v₁ hi₁ hv₁
  obtain ⟨k₂, _, hk₂⟩ := hmin M₂ i₂ v₂ hi₂ hv₂
  let p₁ := k₁ ≫ q₁
  let p₂ := k₂ ≫ q₂
  have hp₁v : linearMap p₁ v ≠ 0 := fun h ↦
    hqv₁ ((congrArg (linearMap q₁) hk₁).symm.trans h)
  have hp₂v : linearMap p₂ v ≠ 0 := fun h ↦
    hqv₂ ((congrArg (linearMap q₂) hk₂).symm.trans h)
  have hp₁ : p₁ ≠ 0 := fun h ↦ hp₁v (by rw [h, linearMap_zero, LinearMap.zero_apply])
  have hp₂ : p₂ ≠ 0 := fun h ↦ hp₂v (by rw [h, linearMap_zero, LinearMap.zero_apply])
  have hps₁ := surjective_of_nonzero_of_irreducible p₁ hY₁ hp₁
  have hps₂ := surjective_of_nonzero_of_irreducible p₂ hY₂ hp₂
  let _ := N.coaction
  let H := TauCeti.Comodule.Hom ℂ A T N.V
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let j : H →ₗ[ℂ] TauCeti.Comodule.Hom ℂ A T V.V :=
    RationalComodule.postcompose (toComoduleHom (morphism_intertwines i))
  have hj : Function.Injective j :=
    RationalComodule.postcompose_injective (toComoduleHom (morphism_intertwines i)) hi
  let _ : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ A T V.V) :=
    FiniteDimensional.of_finrank_pos (by rw [hm]; exact Nat.zero_lt_one)
  let _ : FiniteDimensional ℂ H := FiniteDimensional.of_injective j hj
  obtain ⟨a, ha⟩ := RationalComodule.postcompose_surjective hred
    (toComoduleHom (morphism_intertwines p₁)) hps₁ f₁
  have hane : (a : H) ≠ 0 := by
    intro e
    have h : linearMap p₁ (a t) = f₁ t := DFunLike.congr_fun ha t
    rw [e, TauCeti.Comodule.Hom.zero_apply, map_zero] at h
    exact ht h.symm
  have hdim : Module.finrank ℂ H = 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hj
    rw [hm] at hle
    have hpos : 0 < Module.finrank ℂ H :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨a, hane⟩
    omega
  exact nonempty_iso_of_irreducible_quotients_of_compact_multiplicity_one
    p₁ p₂ hps₁ hps₂ hY₁ hY₂ hred c ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hdim

end ClassicalFPP.PairModule
