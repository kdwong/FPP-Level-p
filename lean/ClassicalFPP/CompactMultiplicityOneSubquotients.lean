import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.PairIrreducibleSubquotientOfVector

noncomputable section

open CategoryTheory

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- When a simple compact type occurs with multiplicity one, any two
irreducible subquotients containing that type are isomorphic. -/
theorem nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    {V Y₁ Y₂ : Representations.{u} P}
    (hA : RationalComodule.AlgebraicPointsSeparate A)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (hY₁ : Y₁.IsIrreducible) (hY₂ : Y₂.IsIrreducible)
    (hsub₁ : Representations.IsSubquotient Y₁ V)
    (hsub₂ : Representations.IsSubquotient Y₂ V)
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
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

end ClassicalFPP.Representations
