import SharedGK.Modules.Basic
import Mathlib.RingTheory.SimpleModule.Rank

/-! Finite compact multiplicities and one-dimensional algebraic pair
modules. In particular, every line is a simple Harish-Chandra module. -/

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

theorem finiteMultiplicity_of_finite_space {A V : Type}
    [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (c : TauCeti.Comodule ℂ A V) :
    FiniteTypeMultiplicities c := by
  let _ := c
  intro n τ _
  let _ := τ
  let T := TauCeti.Comodule.Hom ℂ A (Fin n → ℂ) V
  let J : T →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective J TauCeti.Comodule.Hom.toLinearMap_injective

namespace Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (Z : Representations.{0} P)

theorem irreducible_of_line (hZ : finrank ℂ Z.V = 1) : Z.IsIrreducible := by
  letI := Z.coaction
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; norm_num)
  letI : IsSimpleModule ℂ Z.V := isSimpleModule_iff_finrank_eq_one.mpr hZ
  refine ⟨Module.nontrivial_of_finrank_pos (by rw [hZ]; norm_num : 0 < finrank ℂ Z.V),?_⟩
  intro T _
  rcases eq_bot_or_eq_top T.toSubmodule with ht | ht
  · left
    apply TauCeti.Subcomodule.ext
    intro v
    change v ∈ T.toSubmodule ↔ v = 0
    rw [ht]
    rfl
  · right
    apply TauCeti.Subcomodule.ext
    intro v
    change v ∈ T.toSubmodule ↔ True
    rw [ht]
    rfl

theorem harishChandra_of_line (hz : finrank ℂ Z.V = 1) : Z.IsHarishChandra := by
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hz]; norm_num)
  exact (Z.isHC_iff_of_simple (Z.irreducible_of_line hz)).mpr
    (finiteMultiplicity_of_finite_space Z.coaction)

end Representations
end ClassicalFPP
