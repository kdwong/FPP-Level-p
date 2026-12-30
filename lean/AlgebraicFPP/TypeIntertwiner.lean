import ClassicalFPP.PairHermitianMultiplicity

/-! A constituent of multiplicity one under an intertwining operator. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option autoImplicit false
set_option maxHeartbeats 650000

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {X Y N : Representations.{u} P}
  {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

/-- Suppose that an irreducible subquotient contains a compact type
of multiplicity one in the ambient module. An operator nonzero on that
type carries the same constituent into its target. No irreducibility
assumption on the image of the operator is required. -/
theorem IsSubquotient.of_intertwiner_nonzero_on_type
    (hX : Representations.IsSubquotient X Y) (hx : X.IsIrreducible)
    (hred : IsLinearlyReductive.{u} B) (c : TauCeti.Comodule ℂ B T)
    (hocc : letI := c; letI := X.coaction
      ∃ v : TauCeti.Comodule.Hom ℂ B T X.V, v.toLinearMap ≠ 0)
    (hm : letI := c; letI := Y.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B T Y.V) = 1)
    (q : Y ⟶ N)
    (hn : letI := c; letI := Y.coaction
      ∃ (a : TauCeti.Comodule.Hom ℂ B T Y.V) (t : T), linearMap q (a t) ≠ 0) :
    Representations.IsSubquotient X N := by
  obtain ⟨S, i, r, hi, hr⟩ := hX
  let f := i ≫ q
  let k := kernelInclusion f
  have hzero : k ≫ r = 0 := by
    by_contra hz
    let _ := c
    let _ := Y.coaction
    let _ := X.coaction
    let _ := S.coaction
    let _ := (linearKernel f).asGK.coaction
    let _ : AddCommGroup (TauCeti.Comodule.Hom ℂ B T Y.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    obtain ⟨v, hv⟩ := hocc
    obtain ⟨w, hw⟩ := RationalComodule.postcompose_surjective hred
      (toComoduleHom (morphism_intertwines (k ≫ r)))
      (surjective_of_nonzero_of_irreducible (k ≫ r) hx hz) v
    let b := (toComoduleHom (morphism_intertwines (k ≫ i))).comp w
    have hb : b ≠ 0 := by
      intro e
      apply hv
      apply LinearMap.ext
      intro t
      have h₁ : linearMap i (linearMap k (w t)) = 0 := by
        change b t = 0
        rw [e, TauCeti.Comodule.Hom.zero_apply]
      have h₂ : linearMap k (w t) = 0 := hi (h₁.trans (map_zero _).symm)
      have h₃ : linearMap r (linearMap k (w t)) = v t := DFunLike.congr_fun hw t
      exact h₃.symm.trans ((congrArg (linearMap r) h₂).trans (map_zero _))
    obtain ⟨a, t, ht⟩ := hn
    obtain ⟨z, hz'⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hm a
    have hbq : linearMap q (b t) = 0 :=
      LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp f)) (w t)
    apply ht
    have ha : z • b t = a t := DFunLike.congr_fun hz' t
    rw [← ha, map_smul, hbq, smul_zero]
  let p := intertwinerToImage f
  have hker : (linearMap p).ker ≤ (linearMap r).ker := by
    rw [ker_intertwinerToImage, ← range_kernelInclusion]
    rintro _ ⟨s, rfl⟩
    exact LinearMap.congr_fun (congrArg linearMap hzero) s
  obtain ⟨e, he⟩ := exists_factor_of_kernel_le p (intertwinerToImage_surjective f) r hker
  refine ⟨_, ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines,
    e, Subtype.val_injective, ?_⟩
  intro x
  obtain ⟨s, hs⟩ := hr x
  exact ⟨linearMap p s, (LinearMap.congr_fun (congrArg linearMap he) s).trans hs⟩

end ClassicalFPP.Representations
