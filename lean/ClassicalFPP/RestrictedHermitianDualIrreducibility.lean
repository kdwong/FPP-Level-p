import ClassicalFPP.ConjugateMultiplicityPreservation
import ClassicalFPP.AlgebraicHermitianScalarUniqueness
import ClassicalFPP.HermitianDualSelfAdjunction
import ClassicalFPP.RestrictedDualFiniteSupport
import ClassicalFPP.CompactFiniteTypeCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke
open scoped ComplexConjugate

namespace ClassicalFPP.RationalComodule

universe u

variable {B V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)

/-- With a normalized integral, rational linear functionals separate the
vectors of every rational comodule. -/
theorem exists_restrictedDual_evaluation_ne_zero
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    {v : V} (hv : v ≠ 0) :
    ∃ ψ : RestrictedDual c hB, restrictedDualEvaluation c hB ψ v ≠ 0 := by
  letI := c
  obtain ⟨S, hS, hvS⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) v
  letI := S.instComodule
  letI : FiniteDimensional ℂ S := hS
  let x : S := ⟨v, hvS⟩
  have hx : x ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  let g := (restrictedDualFiniteEquiv S.instComodule hB).symm f
  obtain ⟨r, hr, hri⟩ := exists_colinear_generalized_inverse S.instComodule c hB l hl h₁
    S.subtype.toLinearMap S.subtype.map_coact
  let F : Hom ℂ B V S := ⟨r, hr⟩
  have hrx : F v = x := Subtype.ext (hri x)
  refine ⟨restrictedDualTranspose c hB S.instComodule F g, ?_⟩
  rw [restrictedDualTranspose_evaluation, hrx]
  have he : restrictedDualEvaluation S.instComodule hB g = f :=
    (restrictedDualFiniteEquiv S.instComodule hB).apply_symm_apply f
  rwa [he]

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation:max "H" X:arg => restrictedHermitianDual X γ hB hP
local notation:max "ev" X:arg => restrictedHermitianEvaluation X γ hB hP
local notation "l" => CompactHecke.localUnit D hD (Singleton.singleton i₀)

include D hD hDfin i₀ h₀ in
/-- Finite compact multiplicities are preserved by the restricted
Hermitian dual. The transposed pairing is determined on a finite
compact cut of the conjugate module. -/
theorem restrictedHermitianDual_finiteMultiplicity
    (X : Representations.{u} P)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := X.coaction
      Module.Finite ℂ (Hom ℂ B U X.V))
    (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B U) :
    letI := c; letI := (H X).coaction
    letI : AddCommGroup (Hom ℂ B U (H X).V) := Module.addCommMonoidToAddCommGroup ℂ
    FiniteDimensional ℂ (Hom ℂ B U (H X).V) := by
  let Y := conjugateModule X γ hB
  let d := finiteDual c hB
  letI := c
  letI := d
  letI := Y.coaction
  letI := (H X).coaction
  let F := Hom ℂ B U (H X).V
  letI : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ (ConjugateSpace (Module.Dual ℂ U)) :=
    Module.Finite.of_surjective (ConjugateSpace.of (Module.Dual ℂ U)).toLinearMap
      (ConjugateSpace.of (Module.Dual ℂ U)).surjective
  let E : (H X).V →ₗ[ℂ] Module.Dual ℂ Y.V := restrictedDualEvaluation Y.coaction hB
  obtain ⟨s, hs⟩ := inverseCut_eventually_id_on_finiteType D hD d
    (ConjugateSpace.of (Module.Dual ℂ U)).symm.toLinearMap
  have hu (φ : Module.Dual ℂ U) : inverseCut D hD d s φ = φ := by
    simpa using hs s (Finset.Subset.refl s) (ConjugateSpace.of (Module.Dual ℂ U) φ)
  let e := inverseCut D hD Y.coaction s
  letI : FiniteDimensional ℂ e.range :=
    finite_range_inverseCut_of_finiteMultiplicity D hD hDfin Y.coaction hB i₀ h₀
      (fun _ _ _ _ a ↦ finite_hom_conjugateModule X hB γ a hfin) s
  let L (f : F) : Y.V →ₗ[ℂ] Module.Dual ℂ U := (E.comp f.toLinearMap).flip
  let tr (f : F) : Hom ℂ B Y.V (Module.Dual ℂ U) := ⟨L f, by
    apply colinear_of_algebraicPoints hB (L f)
    intro p y
    ext u
    let q := toConv p
    have hn := atPoint_natural (q⁻¹).ofConv f.toLinearMap f.map_coact u
    change atPoint (q⁻¹).ofConv (H X).coaction (f u) =
      f (atPoint (q⁻¹).ofConv c u) at hn
    change E (f u) (atPoint q.ofConv Y.coaction y) = atPoint q.ofConv d (L f y) u
    rw [finiteDual_atPoint, show L f y (atPoint (q⁻¹).ofConv c u) =
      E (f (atPoint (q⁻¹).ofConv c u)) y from rfl, ← hn]
    have he := restrictedDual_atPoint Y.coaction hB q⁻¹ (f u) y
    rw [inv_inv] at he
    erw [restrictedHermitianDual_coaction X γ hB hP]
    exact he.symm⟩
  have htr (f : F) (y : Y.V) (u : U) : (tr f) y u = E (f u) y := rfl
  have hcut (f : F) (y : Y.V) : tr f (e y) = tr f y := by
    rw [← hu (tr f y)]
    change tr f ((LinearMap.tensorComponent _).comp Y.coaction.coact y) =
      (LinearMap.tensorComponent _).comp d.coact (tr f y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (tr f).map_coact_apply,
      LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  let j : F →ₗ[ℂ] (e.range →ₗ[ℂ] Module.Dual ℂ U) :=
    { toFun := fun f ↦ (tr f).toLinearMap.comp e.range.subtype
      map_add' := fun f g ↦ by
        ext y u
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
        change (tr (f + g)) (y : Y.V) u = (tr f) (y : Y.V) u + (tr g) (y : Y.V) u
        rw [htr, htr, htr]
        change E (f u + g u) (y : Y.V) = E (f u) (y : Y.V) + E (g u) (y : Y.V)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun a f ↦ by
        ext y u
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, RingHom.id_apply]
        change (tr (a • f)) (y : Y.V) u = a • (tr f) (y : Y.V) u
        rw [htr, htr]
        change E (a • f u) (y : Y.V) = a • E (f u) (y : Y.V)
        rw [map_smul, LinearMap.smul_apply] }
  apply FiniteDimensional.of_injective j
  intro f g hfg
  apply Hom.ext
  intro u
  apply restrictedDualEvaluation_injective Y.coaction hB
  ext y
  change E (f u) y = E (g u) y
  rw [← htr, ← htr]
  rw [← hcut f y, ← hcut g y]
  exact congrArg (fun a : e.range →ₗ[ℂ] Module.Dual ℂ U ↦ a (e.rangeRestrict y) u) hfg

include D hD hDfin i₀ h₀ in
/-- The restricted Hermitian dual of an irreducible admissible joint module
is irreducible. -/
theorem restrictedHermitianDual_isIrreducible_of_finiteMultiplicity
    (X : Representations.{u} P) (hX : X.IsIrreducible)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := X.coaction
      Module.Finite ℂ (Hom ℂ B U X.V)) :
    (H X).IsIrreducible := by
  let Y := conjugateModule X γ hB
  letI := X.coaction
  letI := (H X).coaction
  letI : Nontrivial X.V := hX.1
  have hl := CompactHecke.integralAtTrivial_left D hD i₀ h₀
  have h₁ := CompactHecke.integralAtTrivial_one D hD i₀ h₀
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
    have hx' : ConjugateSpace.of X.V x ≠ 0 := by simpa using hx
    obtain ⟨f, hf⟩ := exists_restrictedDual_evaluation_ne_zero Y.coaction hB l hl h₁ hx'
    exact ⟨⟨f, 0, fun hz ↦ hf (by rw [hz, map_zero, LinearMap.zero_apply])⟩⟩
  · intro S hS
    by_cases hSb : S = ⊥
    · exact Or.inl hSb
    right
    let N : (H X).StableSubmodule := ⟨S, hS⟩
    let i : N.asGK ⟶ H X := ofMap N.inclusion N.inclusion_intertwines
    let f := restrictedHermitianTranspose γ hB hP i
    let K := stableKernel (morphism_intertwines f)
    have hsep (y : Y.V)
        (hy : ∀ x : N.asGK.V,
          restrictedDualEvaluation Y.coaction hB (linearMap i x) y = 0) : y = 0 := by
      obtain ⟨v, rfl⟩ := (ConjugateSpace.of X.V).surjective y
      have hk : v ∈ K.carrier := by
        change linearMap f v = 0
        apply restrictedHermitianEvaluation_injective N.asGK γ hB hP
        ext x
        rw [restrictedHermitianTranspose_evaluation]
        change conj (restrictedDualEvaluation Y.coaction hB (linearMap i x)
          (ConjugateSpace.of X.V v)) = _
        rw [hy x, map_zero, map_zero, LinearMap.zero_apply]
      rcases hX.2 K.carrier K.stable with hK | hK
      · have hv : v = 0 := by simpa only [hK, TauCeti.Subcomodule.mem_bot] using hk
        rw [hv, map_zero]
      · exfalso
        apply hSb
        apply eq_bot_iff.mpr
        intro w hw
        let z : N.asGK.V := ⟨w, hw⟩
        apply TauCeti.Subcomodule.mem_bot.mpr
        exact restrictedHermitianEvaluation_injective X γ hB hP (by
          ext v
          have hv : v ∈ K.carrier := hK ▸ TauCeti.Subcomodule.mem_top v
          change linearMap f v = 0 at hv
          have he := restrictedHermitianTranspose_evaluation γ hB hP i v z
          rw [hv, map_zero, LinearMap.zero_apply] at he
          change ev X (linearMap i z) v = (ev X 0) v
          rw [map_zero, LinearMap.zero_apply]
          simpa using congrArg conj he.symm)
    have hcut (s : Finset ι) : FiniteDimensional ℂ
        (LinearMap.range (CompactHecke.inverseCut D hD Y.coaction s)) :=
      CompactHecke.finite_range_inverseCut_of_finiteMultiplicity D hD hDfin
        Y.coaction hB i₀ h₀
        (fun _ _ _ _ c ↦ finite_hom_conjugateModule X hB γ c hfin) s
    have hi := PairHecke.surjective_restrictedDual_of_separating_finiteSupport
      D hD hDfin hP hB i hsep hcut
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨z, hz⟩ := hi w
    exact hz ▸ z.property

end ClassicalFPP.Representations
