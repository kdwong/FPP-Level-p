import AlgebraicFPP.Symplectic.SimpleEigenvalue
import ClassicalFPP.RationalFirstLevel

/-! Eigenvectors on a compact type of multiplicity one in a direct summand. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation]
    {M X Y : Representations.{u} P}

open private injective_of_nonzero_from_irreducible from ClassicalFPP.SelectedConstituentCommonSource

/-- One eigenvector in an irreducible submodule determines the
restriction of an intertwiner to the whole submodule. -/
theorem eigen_on_simple_submodule (hX : X.IsIrreducible) (i : X ⟶ M)
    (T : M ⟶ M) (c : ℂ) (v : X.V) (hv : v ≠ 0)
    (he : linearMap T (linearMap i v) = c • linearMap i v) (x : X.V) :
    linearMap T (linearMap i x) = c • linearMap i x := by
  have hz : (i ≫ T) + (-c) • i = 0 := by
    by_contra hn
    apply hv
    apply injective_of_nonzero_from_irreducible hX _ hn
    rw [map_zero,linearMap_add,LinearMap.add_apply,linearMap_smul,LinearMap.smul_apply,
      linearMap_comp,LinearMap.comp_apply,he,neg_smul,add_neg_cancel]
  rw [neg_smul,← sub_eq_add_neg] at hz
  exact LinearMap.congr_fun (congrArg linearMap (sub_eq_zero.mp hz)) x

section Compact
variable {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    {Q : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [Q.Presentation] {Z W : Representations.{u} Q}

/-- If a compact type occurs in a submodule and has multiplicity one
in the ambient module, its full isotypic space lies in the submodule. -/
theorem isotypic_le_inclusion (i : Z ⟶ W) (hi : Function.Injective (linearMap i))
    (τ : CompactType A₀) (ho : τ.Occurs Z.coaction)
    (hm : letI := τ.action; letI := W.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) W.V) = 1) :
    τ.isotypic W.coaction ≤ LinearMap.range (linearMap i) := by
  letI := τ.action
  letI := Z.coaction
  letI := W.coaction
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) W.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a,ha⟩ := ho
  let b := (toComoduleHom (morphism_intertwines i)).comp a
  have hb : b ≠ 0 := by
    intro h
    apply ha
    apply LinearMap.ext
    intro t
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    change b t = 0
    rw [h,TauCeti.Comodule.Hom.zero_apply]
  apply iSup_le
  intro f
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hm f
  rintro _ ⟨t,rfl⟩
  refine ⟨c • a t,?_⟩
  rw [map_smul]
  exact DFunLike.congr_fun hc t

end Compact
end ClassicalFPP.Representations
