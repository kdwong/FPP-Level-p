import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.CompactTypeDescent

/-! Equivariant retractions onto a compact type of multiplicity one. -/

noncomputable section

open TauCeti.Comodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option maxHeartbeats 480000

universe u

variable {B U V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [c : TauCeti.Comodule ℂ B U] [d : TauCeti.Comodule ℂ B V]
  (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{u} B)

include hB hr in
/-- The normalized integral splits the restriction of a homomorphism
to its image. -/
theorem exists_inner_inverse (f : Hom ℂ B U V) :
    ∃ q : Hom ℂ B V U, ∀ u, f (q (f u)) = f u := by
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition hB hr
  let := E.decidable
  obtain ⟨q, hq, h⟩ := exists_colinear_generalized_inverse c d hB
    (localUnit E.summand E.internal {E.trivial})
    (integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq)
    (integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq)
    f.toLinearMap f.map_coact
  exact ⟨⟨q, hq⟩, h⟩

include hB hr in
/-- Two equivariant maps to a type of multiplicity one which agree
on the chosen copy agree everywhere. -/
theorem hom_ext_of_multiplicity_one (i : Hom ℂ B U V) (hi : i ≠ 0)
    (hm : Module.finrank ℂ (Hom ℂ B U V) = 1)
    (f g : Hom ℂ B V U) (h : ∀ u, f (i u) = g (i u)) : f = g := by
  let _ : AddCommGroup (Hom ℂ B U V) := Module.addCommMonoidToAddCommGroup ℂ
  let d₀ : V →ₗ[ℂ] U := f.toLinearMap - g.toLinearMap
  have hd : d₀.rTensor B ∘ₗ d.coact = c.coact ∘ₗ d₀ := by
    unfold d₀
    rw [LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    simpa only [LinearMap.rTensor_def] using congrArg₂ (· - ·) f.map_coact g.map_coact
  let δ : Hom ℂ B V U := ⟨d₀, hd⟩
  obtain ⟨q, hq⟩ := exists_inner_inverse hB hr δ
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hm q
  apply Hom.ext
  intro v
  have hv : δ (q (δ v)) = δ v := hq v
  have hz' : z • i (δ v) = q (δ v) := DFunLike.congr_fun hz (δ v)
  rw [← hz'] at hv
  have he : δ (i (δ v)) = 0 := sub_eq_zero.mpr (h (δ v))
  change δ.toLinearMap (z • i (δ v)) = δ v at hv
  rw [map_smul, show δ.toLinearMap (i (δ v)) = 0 from he, smul_zero] at hv
  exact sub_eq_zero.mp hv.symm

include hB hr in
/-- Every simple compact submodule admits an equivariant retraction. -/
theorem exists_type_retraction
    (hs : ∀ W : TauCeti.Subcomodule ℂ B U, W = ⊥ ∨ W = ⊤)
    (i : Hom ℂ B U V) (hi : i.toLinearMap ≠ 0) :
    ∃ p : Hom ℂ B V U, ∀ u, p (i u) = u := by
  obtain ⟨p, hp⟩ := exists_inner_inverse hB hr i
  exact ⟨p, fun u ↦ simple_hom_injective c d hs i hi (hp u)⟩

end ClassicalFPP.RationalComodule
