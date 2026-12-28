import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.PairComplex

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.Representations

namespace ClassicalFPP.SectionThree

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

set_option hygiene false in
local notation "Pair" => Representations.{u} P

/-- Pull back a selected submodule along a morphism. One vector mapping
nontrivially to the irreducible quotient suffices for the pullback to
have the same quotient. Every compatible pair of vectors lifts to it. -/
theorem exists_subquotient_pullback_of_nonzero
    {B C S X : Pair} (f : B ⟶ C) (i : S ⟶ C) (q : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hX : X.IsIrreducible)
    (h : ∃ (v : B.V) (z : S.V), linearMap f v = linearMap i z ∧ linearMap q z ≠ 0) :
    ∃ (T : Pair) (j : T ⟶ B) (p : T ⟶ S),
      Function.Injective (linearMap j) ∧ Function.Surjective (linearMap (p ≫ q)) ∧
      j ≫ f = p ≫ i ∧ ∀ (v : B.V) (z : S.V), linearMap f v = linearMap i z →
        ∃ k : T.V, linearMap j k = v ∧ linearMap p k = z := by
  let t : productPair B S ⟶ C := (productFst B S ≫ f) - (productSnd B S ≫ i)
  let T := (linearKernel t).asGK
  let j : T ⟶ B := kernelInclusion t ≫ productFst B S
  let p : T ⟶ S := kernelInclusion t ≫ productSnd B S
  have hc : j ≫ f = p ≫ i := by
    apply sub_eq_zero.mp
    change (kernelInclusion t ≫ productFst B S ≫ f) -
      (kernelInclusion t ≫ productSnd B S ≫ i) = 0
    rw [← Preadditive.comp_sub]
    exact kernelInclusion_comp t
  have hlift (v : B.V) (z : S.V) (hv : linearMap f v = linearMap i z) :
      ∃ k : T.V, linearMap j k = v ∧ linearMap p k = z := by
    let k : T.V := ⟨(v, z), LinearMap.mem_ker.mpr (show linearMap t (v, z) = 0 by
      change linearMap f v - linearMap i z = 0
      exact sub_eq_zero.mpr hv)⟩
    exact ⟨k, rfl, rfl⟩
  have hj : Function.Injective (linearMap j) := by
    intro x y hxy
    have hp : linearMap p x = linearMap p y := by
      apply hi
      have e := LinearMap.congr_fun (congrArg linearMap hc)
      exact (e x).symm.trans ((congrArg (linearMap f) hxy).trans (e y))
    exact kernelInclusion_injective t (Prod.ext hxy hp)
  have hq : p ≫ q ≠ 0 := by
    obtain ⟨v, z, hv, hz⟩ := h
    obtain ⟨k, -, hk⟩ := hlift v z hv
    intro eq
    apply hz
    have h₀ := LinearMap.congr_fun (congrArg linearMap eq) k
    simpa only [linearMap_comp, LinearMap.comp_apply, hk, linearMap_zero, LinearMap.zero_apply] using h₀
  exact ⟨T, j, p, hj, surjective_of_nonzero_of_irreducible _ hX hq, hc, hlift⟩

/-- If the quotient vanishes on the kernel of the composite, its
realization descends to the image of that composite. -/
theorem isPairSubquotient_of_quotient_vanishes_on_kernel
    {S C X : Pair} (t : S ⟶ C) (q : S ⟶ X)
    (hq : Function.Surjective (linearMap q)) (hqk : kernelInclusion t ≫ q = 0) :
    Representations.IsSubquotient X C := by
  letI := S.coaction
  letI := C.coaction
  let k := kernelInclusion t
  let T := linearImage t
  let j : T.asGK ⟶ C := ofMap T.inclusion T.inclusion_intertwines
  have hj : Function.Injective (linearMap j) := Subtype.val_injective
  let p₀ : S.V →ₗ[ℂ] T.asGK.V :=
    (linearMap t).codRestrict T.carrier.toSubmodule (fun v ↦
      TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩)
  have hp₀ : (linearMap j).comp p₀ = linearMap t := rfl
  let p : S ⟶ T.asGK := ofMap p₀
    (intertwines_of_injective_comp (morphism_intertwines j) hj (hp₀ ▸ morphism_intertwines t))
  have hp : Function.Surjective (linearMap p) := by
    intro u
    obtain ⟨v, hv⟩ := TauCeti.Comodule.Hom.mem_range.mp u.property
    exact ⟨v, Subtype.ext hv⟩
  have hpker : LinearMap.ker (linearMap p) = LinearMap.range (linearMap k) := by
    rw [range_kernelInclusion]
    ext v
    simp only [LinearMap.mem_ker]
    exact ⟨fun h ↦ (congrArg (linearMap j) h).trans (map_zero _),
      fun h ↦ hj (h.trans (map_zero _).symm)⟩
  have wk : k ≫ p = 0 := by
    apply hom_ext
    change (linearMap p).comp (linearMap k) = 0
    rw [← LinearMap.range_le_ker_iff]
    exact hpker.ge
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc'
    (isColimitCokernelOfKer k p wk hp hpker) q hqk
  refine ⟨T.asGK, j, r, hj, ?_⟩
  intro x
  obtain ⟨s, rfl⟩ := hq x
  exact ⟨linearMap p s, LinearMap.congr_fun (congrArg linearMap hr) s⟩

/-- An irreducible constituent occurring in a specified finite
compact type survives a morphism injective on that multiplicity space. -/
theorem _root_.ClassicalFPP.Representations.IsSubquotient.of_compactMultiplicity_injective
    {B C X : Pair} (h : Representations.IsSubquotient X B) (hX : X.IsIrreducible)
    (hA : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T) (f : B ⟶ C)
    (hocc : letI := c; letI := X.coaction
      ∃ v : TauCeti.Comodule.Hom ℂ A T X.V, v ≠ 0)
    (hf : letI := c; letI := B.coaction; letI := C.coaction
      Function.Injective (RationalComodule.postcompose (U := T)
        (toComoduleHom (morphism_intertwines f)))) :
    Representations.IsSubquotient X C := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  let t := i ≫ f
  let k := kernelInclusion t
  apply isPairSubquotient_of_quotient_vanishes_on_kernel t q hq
  by_contra hk
  have hsurj := surjective_of_nonzero_of_irreducible (k ≫ q) hX hk
  letI := c
  letI := B.coaction
  letI := C.coaction
  letI := X.coaction
  letI := (linearKernel t).asGK.coaction
  obtain ⟨a, ha⟩ := hocc
  obtain ⟨b, hb⟩ := RationalComodule.postcompose_surjective hA
    (toComoduleHom (morphism_intertwines (k ≫ q))) hsurj a
  have hb₀ : b ≠ 0 := by
    intro he
    apply ha
    rw [← hb, he, map_zero]
  let j := toComoduleHom (morphism_intertwines (k ≫ i))
  have hji : Function.Injective j := hi.comp (kernelInclusion_injective t)
  have hzero : (toComoduleHom (morphism_intertwines f)).comp (j.comp b) = 0 := by
    ext v
    exact LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp t)) (b v)
  apply hb₀
  apply RationalComodule.postcompose_injective (U := T) j hji
  apply hf
  calc
    RationalComodule.postcompose (toComoduleHom (morphism_intertwines f))
        (RationalComodule.postcompose j b) = 0 := hzero
    _ = RationalComodule.postcompose (toComoduleHom (morphism_intertwines f))
        (RationalComodule.postcompose j (0 : TauCeti.Comodule.Hom ℂ A T _)) := by
      simp only [map_zero]

/-- A surjection lifts a realization of a subquotient to its domain. -/
theorem _root_.ClassicalFPP.Representations.IsSubquotient.of_surjective_morphism {B C X : Pair} (h : Representations.IsSubquotient X C)
    (hX : X.IsIrreducible) (f : B ⟶ C) (hf : Function.Surjective (linearMap f)) :
    Representations.IsSubquotient X B := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  letI := hX.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
  obtain ⟨z, hz⟩ := hq x
  obtain ⟨v, hv⟩ := hf (linearMap i z)
  obtain ⟨T, j, p, hj, hp, _, _⟩ := exists_subquotient_pullback_of_nonzero f i q hi hX
    ⟨v, z, hv, hz.symm ▸ hx⟩
  exact ⟨T, j, p ≫ q, hj, hp⟩

/-- An irreducible subquotient of the middle object of an exact
sequence is a subquotient of one of the two adjacent objects. -/
theorem _root_.ClassicalFPP.Representations.IsSubquotient.of_exact {X : Pair} (hX : X.IsIrreducible)
    (E : ShortComplex Pair) (he : E.Exact) (h : Representations.IsSubquotient X E.X₂) :
    Representations.IsSubquotient X E.X₁ ∨ Representations.IsSubquotient X E.X₃ := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  let t := i ≫ E.g
  let k := kernelInclusion t
  by_cases hqk : k ≫ q = 0
  · exact Or.inr (isPairSubquotient_of_quotient_vanishes_on_kernel t q hq hqk)
  · left
    have hn : ∃ x : (linearKernel t).asGK.V, linearMap (k ≫ q) x ≠ 0 := by
      by_contra! hn
      exact hqk (hom_ext (LinearMap.ext (fun v ↦ (hn v).trans (LinearMap.zero_apply v).symm)))
    obtain ⟨v, hv⟩ := hn
    let z := linearMap k v
    have hz : (linearMap i) z ∈ LinearMap.ker (linearMap E.g) :=
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp t)) v)
    have hx := (shortComplex_exact_iff_range E).mp he
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hx.symm ▸ hz)
    obtain ⟨T, j, p, hj, hp, _, _⟩ :=
      exists_subquotient_pullback_of_nonzero E.f i q hi hX ⟨w, z, hw, hv⟩
    exact ⟨T, j, p ≫ q, hj, hp⟩

end ClassicalFPP.SectionThree
