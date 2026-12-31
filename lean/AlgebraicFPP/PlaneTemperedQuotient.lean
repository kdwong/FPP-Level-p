import SharedGK.Modules.Basic
import AlgebraicFPP.SimpleSummandProjection
import ClassicalFPP.SectionFourDeformationByFactors
import ClassicalFPP.SectionSevenAlgebraicOrientation

/-! Lemma 7.5. At zero real exponent a semisimple standard module
with the Langlands quotient property is already irreducible. -/

noncomputable section
open CategoryTheory Module Representation Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false

namespace ClassicalFPP
open Representations RationalComodule

namespace Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{0} P}

/-- Each nonzero vector survives in a simple quotient. If all simple
quotients have the same kernel, that kernel must therefore vanish. -/
theorem LocallyFiniteSum.irreducible_of_unique_kernel (h : X.LocallyFiniteSum)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q)) (hy : Y.IsIrreducible)
    (hu : ∀ {Z : Representations.{0} P} (p : X ⟶ Z),
      Function.Surjective (linearMap p) → Z.IsIrreducible →
      (linearMap q).ker = (linearMap p).ker) : X.IsIrreducible := by
  have hi : Function.Injective (linearMap q) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    change v = 0
    by_contra hn
    obtain ⟨Z, p, hz, hp⟩ := h.simple_projection v hn
    have hp' : p ≠ 0 := fun e ↦ hp (by rw [e, linearMap_zero, LinearMap.zero_apply])
    rw [hu p (surjective_of_nonzero_of_irreducible p hz hp') hz] at hv
    exact hp hv
  exact irreducible_pullback_iso (isoOfBijective q ⟨hi,hq⟩) hy

/-- It suffices that a multiplicity-one compact type be retained by
every simple quotient. No uniqueness of quotient maps is assumed. -/
theorem LocallyFiniteSum.irreducible_of_common_type (h : X.LocallyFiniteSum)
    (hred : IsLinearlyReductive.{0} A)
    {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (hm : letI := c; letI := X.coaction
      finrank ℂ (TauCeti.Comodule.Hom ℂ A T X.V) = 1)
    (ho : ∀ {Z : Representations.{0} P} (p : X ⟶ Z),
      Function.Surjective (linearMap p) → Z.IsIrreducible →
      letI := c; letI := Z.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T Z.V, f.toLinearMap ≠ 0) :
    X.IsIrreducible := by
  let _ := c
  let _ := X.coaction
  have : Nontrivial (TauCeti.Comodule.Hom ℂ A T X.V) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hm]; decide)
  obtain ⟨f,hf⟩ := exists_ne (0 : TauCeti.Comodule.Hom ℂ A T X.V)
  obtain ⟨t,ht⟩ : ∃ t, f t ≠ 0 := by
    by_contra! hf'
    exact hf (TauCeti.Comodule.Hom.ext hf')
  obtain ⟨Y,q,hy,hq⟩ := h.simple_projection (f t) ht
  have hq' := surjective_of_nonzero_of_irreducible q hy
    (fun e ↦ hq (by rw [e, linearMap_zero, LinearMap.zero_apply]))
  apply h.irreducible_of_unique_kernel q hq' hy
  intro Z p hp hz
  obtain ⟨e,he⟩ := exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    q p hq' hp hy hz hred c (ho q hq' hy) (ho p hp hz) hm
  have hi : Function.Injective (linearMap e.hom) :=
    Function.LeftInverse.injective (g := linearMap e.inv) (fun v ↦
      LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v)
  rw [← he, linearMap_comp]
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, map_eq_zero_iff _ hi]

end Representations

namespace SectionSeven
variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    [Group K] {χ : K →* ℤˣ} {r : K}
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (X : Representations.{0} P)

include hk in
/-- The orientation argument of Lemma 7.5 using lowest-type retention
and the retractions of unitary induction at zero real exponent. -/
theorem lemma75_of_retention (ha : X.IsHarishChandra)
    (hs : X.LocallyFiniteSum) (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (δ : CompactType A)
    (hm : letI := δ.action; letI := X.coaction
      finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) X.V) = 1)
    (ho : ∀ {Z : Representations.{0} P} (p : X ⟶ Z),
      Function.Surjective (linearMap p) → Z.IsIrreducible → δ.Occurs Z.coaction)
    (R : Reflection χ r)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (comm : ∀ Y v, T.op (X.action Y v) = X.action Y (T.op v)) :
    T.Splits X.action :=
  lemma75 κ hk X (hs.irreducible_of_common_type hred δ.action hm ho) ha R T comm

end SectionSeven
end ClassicalFPP

#print axioms ClassicalFPP.SectionSeven.lemma75_of_retention
