import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.PairHermitianSymmetrization
import ClassicalFPP.SelectedGeneratorHermitianDescent
import ClassicalFPP.RestrictedHermitianDualIrreducibility
import ClassicalFPP.SelectedConstituentCommonSource

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u

section DualPairing

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {W X T : Representations.{u} P} (γ : PairConjugation P)
  (hA : AlgebraicPointsSeparate A) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDualFunctor γ hA hP
local notation "ev" => restrictedHermitianEvaluation W γ hA hP

/-- A pairing against a simple finite-dimensional type vanishes on the
quotient kernel in the evaluation argument whenever the quotient is
injective on the multiplicity space of that type. -/
theorem dualPairing_eq_zero_on_kernel_of_injective_multiplicity [FiniteDimensional ℂ T.V]
    (hred : IsLinearlyReductive.{u} A) (f : W ⟶ (D).obj (op W))
    (a : W ⟶ X) (j : T ⟶ W) (b : T.InvariantHermitianForm γ)
    (hb : b.toForm.Nondegenerate)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤)
    (ha : letI := T.coaction; letI := W.coaction; letI := X.coaction
      Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines a))))
    (x : W.V) (hx : linearMap a x = 0) (v : T.V) :
    ev (linearMap f (linearMap j v)) x = 0 := by
  let e := T.finiteInvariantHermitianDualIso γ hA hP b hb
  let f' := restrictedHermitianTranspose γ hA hP f
  let F := f' ≫ (D).map j.op ≫ e.inv
  letI := T.coaction
  letI := W.coaction
  letI := X.coaction
  have hz : linearMap F x = 0 :=
    map_to_simple_vanishes_on_kernel_of_injective_multiplicity hred hs
      (toComoduleHom (morphism_intertwines a)) ha
      (toComoduleHom (morphism_intertwines F)) x hx
  have he := T.finiteInvariantHermitianDualIso_inv_evaluation γ hA hP b hb
    (linearMap ((D).map j.op) (linearMap f' x)) v
  change b.toForm v (linearMap F x) =
    restrictedHermitianEvaluation T γ hA hP (linearMap ((D).map j.op) (linearMap f' x)) v at he
  rw [hz, map_zero] at he
  have hcomp := restrictedHermitianDualFunctor_evaluation γ hA hP j (linearMap f' x) v
  have htr := restrictedHermitianTranspose_evaluation γ hA hP f x (linearMap j v)
  have h : star (ev (linearMap f (linearMap j v)) x) = 0 := (he.trans (hcomp.trans htr)).symm
  simpa only [star_star, star_zero] using congrArg (star : ℂ → ℂ) h

/-- A comparison with a one-sided pairing descends to a Hermitian form
on its image if its kernel is orthogonal to the generating vectors.
The descended form agrees with the original pairing on every pair of
vectors for which the original pairing is Hermitian. -/
theorem exists_hermitianForm_on_image_of_generators
    (a : W ⟶ X) (f : W ⟶ (D).obj (op W))
    (hker : ∀ x : W.V, linearMap a x = 0 → linearMap f x = 0)
    (S : Set W.V)
    (hgen : Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ g × S ↦
        UniversalEnvelopingAlgebra.lift ℂ W.action d.1 d.2) = ⊤)
    (hS : ∀ v ∈ S, ∀ x : W.V, linearMap a x = 0 → ev (linearMap f v) x = 0) :
    ∃ H : (intertwinerImage a).InvariantHermitianForm γ,
      ∀ v w : W.V, conj (ev (linearMap f v) w) = ev (linearMap f w) v →
        H.toForm (linearMap (intertwinerToImage a) v) (linearMap (intertwinerToImage a) w) =
          ev (linearMap f w) v := by
  obtain ⟨H, hH⟩ := W.exists_invariantHermitianForm_of_hermitianPairings γ hA hP f
  let q := intertwinerToImage a
  have hzero (x : W.V) (hx : linearMap q x = 0) : linearMap a x = 0 := by
    change x ∈ (linearMap (intertwinerToImage a)).ker at hx
    rwa [ker_intertwinerToImage] at hx
  have hvanish := H.vanishes_on_kernel_of_enveloping_generation q S hgen (by
    intro v hv x hx
    have h₁ := hS v hv x (hzero x hx)
    have he : ev (linearMap f x) = 0 :=
      (congrArg (ev) (hker x (hzero x hx))).trans (ev).map_zero
    have h₂ : ev (linearMap f x) v = 0 := LinearMap.congr_fun he v
    have h : star (ev (linearMap f x) v) = ev (linearMap f v) x :=
      (congrArg (star : ℂ → ℂ) h₂).trans ((star_zero ℂ).trans h₁.symm)
    exact (hH x v h).trans h₁)
  obtain ⟨b, hb, _⟩ := H.exists_descendedForm q (intertwinerToImage_surjective a) hvanish
  exact ⟨b, fun v w h ↦ (hb v w).trans (hH v w h)⟩

/-- A projective simple type absent from a module is absent from its
Hermitian dual when the type is isomorphic to its own Hermitian dual. -/
private theorem vanishing_on_hermitian_dual [Projective T]
    (hT : T.IsIrreducible) (e : T ≅ restrictedHermitianDual T γ hA hP)
    (h : ∀ j : T ⟶ W, j = 0) (u : T ⟶ restrictedHermitianDual W γ hA hP) :
    u = 0 := by
  have hz (v : W ⟶ T) : v = 0 := by
    by_contra hv
    letI : Epi v := epi_of_surjective v (surjective_of_nonzero_of_irreducible v hT hv)
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 T) v
    have hid : (𝟙 T) = 0 := by rw [← hs, h s, Limits.zero_comp]
    letI : Nontrivial T.V := hT.1
    obtain ⟨t, ht⟩ := exists_ne (0 : T.V)
    exact ht (LinearMap.congr_fun (congrArg linearMap hid) t)
  have hv (v : W ⟶ restrictedHermitianDual T γ hA hP) : v = 0 := by
    apply (cancel_mono e.inv).mp
    rw [hz (v ≫ e.inv), Limits.zero_comp]
  apply (restrictedHermitianTransposeEquiv (X := T) (Y := W) γ hA hP).injective
  exact (hv _).trans (hv _).symm

end DualPairing

section Restriction

set_option maxHeartbeats 1500000

variable {B g k : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing k] [LieAlgebra ℂ k] {P : GKCoordinates B g} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
  (γ : PairConjugation P) (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
  (ht : i.comp K.inclusion = P.inclusion)
  (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x))
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)

local notation "Res" => restrictLieFunctor i ht ha
local notation "γK" => PairConjugation.restrictLie γ i hi ht ha c hc
local notation "HP" => restrictedHermitianDualFunctor γ hB hP

/-- The restricted pairing agrees on every vector with the original one. -/
private theorem restrictPairing_apply (W : Representations.{u} P)
    (f : W ⟶ (HP).obj (op W)) (v x : W.V) :
    let e := restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK
    restrictedHermitianEvaluation ((Res).obj W) (γK) hB hK
      (linearMap ((Res).map f ≫ e.hom.app (op W)) v) x =
      restrictedHermitianEvaluation W γ hB hP (linearMap f v) x := by
  let e := restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK
  have he := LinearMap.congr_fun
    (linearMap_comp (P := K) ((Res).map f) (e.hom.app (op W))) v
  exact (congrArg (fun y ↦ restrictedHermitianEvaluation ((Res).obj W) (γK) hB hK y x) he).trans
    (restrictedHermitianDual_restrictLieNatIso_evaluation γ i hi ht ha c hc hB hP hK
      W (linearMap f v) x)

include hK in
private theorem restrictPairing_zero
    {W X : Representations.{u} P} (hred : IsLinearlyReductive.{u} B)
    (a : W ⟶ X) (f : W ⟶ (HP).obj (op W))
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (j : T ⟶ (Res).obj W) (b : T.InvariantHermitianForm (γK)) (hb : b.toForm.Nondegenerate)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ B T.V, N = ⊥ ∨ N = ⊤)
    (hm : letI := T.coaction; letI := ((Res).obj W).coaction; letI := ((Res).obj X).coaction
      Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines ((Res).map a)))))
    (x : W.V) (hx : linearMap a x = 0) (t : T.V) :
    restrictedHermitianEvaluation W γ hB hP (linearMap f (linearMap j t)) x = 0 := by
  let e := restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK
  have he := restrictPairing_apply γ i hi ht ha c hc hB hP hK W f (linearMap j t) x
  exact he.symm.trans (dualPairing_eq_zero_on_kernel_of_injective_multiplicity
    (P := K) (W := (Res).obj W) (X := (Res).obj X) (T := T) (γK) hB hK hred
    ((Res).map f ≫ e.hom.app (op W)) ((Res).map a) j b hb hs hm x hx t)

end Restriction

end ClassicalFPP.Representations

namespace ClassicalFPP.CartanPair

open ClassicalFPP.Representations

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hreal : P.AdjointDefinedOverReal)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation hreal
local notation "γK" => P.compactLiePairConjugation hA hreal
local notation "D" => restrictedHermitianDualFunctor γ hA P.preservesBracket

/-- The comparison is generated by compact vectors whose simple
types have injective multiplicity maps. -/
def ComparisonGeneratedByCompactTypes {W X : Representations.{u} P.pairCoordinates}
    (a : W ⟶ X) : Prop :=
  ∃ S : Set W.V, (Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × S ↦
        UniversalEnvelopingAlgebra.lift ℂ W.action d.1 d.2) = ⊤) ∧
    ∀ v ∈ S, ∃ (T : Representations.{u} (P.compactLiePair hA)) (_ : FiniteDimensional ℂ T.V)
      (j : T ⟶ (R).obj W) (b : T.InvariantHermitianForm γK) (t : T.V),
      linearMap j t = v ∧ b.toForm.Nondegenerate ∧
      (letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤) ∧
      (letI := T.coaction; letI := ((R).obj W).coaction; letI := ((R).obj X).coaction
       Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines ((R).map a)))))

/-- A single simple compact type with an injective multiplicity map
suffices when it generates the source. -/
theorem comparisonGeneratedByCompactTypes_of_generator
    {W X : Representations.{u} P.pairCoordinates} (a : W ⟶ X)
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (j : T ⟶ (R).obj W) (b : T.InvariantHermitianForm γK) (hb : b.toForm.Nondegenerate)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤)
    (ha : letI := T.coaction; letI := ((R).obj W).coaction; letI := ((R).obj X).coaction
      Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines ((R).map a)))))
    (hgen : Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × T.V ↦
        UniversalEnvelopingAlgebra.lift ℂ W.action d.1 (linearMap j d.2)) = ⊤) :
    P.ComparisonGeneratedByCompactTypes hreal hA a := by
  refine ⟨Set.range (linearMap j), ?_, ?_⟩
  · apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨u, ⟨linearMap j v, v, rfl⟩⟩, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨T, inferInstance, j, b, v, rfl, hb, hs, ha⟩

set_option maxHeartbeats 1250000 in
private theorem compactGenerator_pairing_zero
    {W X : Representations.{u} P.pairCoordinates}
    (hred : IsLinearlyReductive.{u} A) (a : W ⟶ X) (f : W ⟶ (D).obj (op W))
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (j : T ⟶ (R).obj W) (b : T.InvariantHermitianForm γK) (hb : b.toForm.Nondegenerate)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤)
    (ha : letI := T.coaction; letI := ((R).obj W).coaction; letI := ((R).obj X).coaction
      Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines ((R).map a)))))
    (x : W.V) (hx : linearMap a x = 0) (t : T.V) :
    restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f (linearMap j t)) x = 0 := by
  exact restrictPairing_zero (P := P.pairCoordinates) (K := P.compactLiePair hA)
    γ P.k.incl Subtype.val_injective (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) P.compactLieConjugation (fun _ ↦ rfl)
    hA P.preservesBracket (P.compactLiePair_preservesBracket hA) hred a f T j b hb hs ha x hx t

set_option maxHeartbeats 950000 in
/-- An invariant pairing induces a single Hermitian form on a quotient
generated by compact types whose multiplicities survive injectively.
The quotient form agrees with the given pairing on each pair of vectors
on which the pairing is Hermitian. -/
theorem exists_hermitianForm_on_quotient_of_compactGenerators
    {W X : Representations.{u} P.pairCoordinates}
    (hred : IsLinearlyReductive.{u} A) (q : W ⟶ X)
    (hq : Function.Surjective (linearMap q)) (f : W ⟶ (D).obj (op W))
    (hgen : P.ComparisonGeneratedByCompactTypes hreal hA q) :
    ∃ H : X.InvariantHermitianForm γ,
      ∀ v w : W.V,
        conj (restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f v) w) =
          restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f w) v →
        H.toForm (linearMap q v) (linearMap q w) =
          restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f w) v := by
  obtain ⟨G, hG⟩ := W.exists_invariantHermitianForm_of_hermitianPairings γ hA P.preservesBracket f
  obtain ⟨S, hspan, hS⟩ := hgen
  have horth : ∀ v ∈ S, ∀ x : W.V, linearMap q x = 0 → G.toForm x v = 0 := by
    intro v hv x hx
    obtain ⟨T, hfin, j, b, t, rfl, hb, hs, ha⟩ := hS v hv
    letI := hfin
    exact (G.toDualMorphism_evaluation hA P.preservesBracket x (linearMap j t)).symm.trans
      (P.compactGenerator_pairing_zero hreal hA hred q (G.toDualMorphism hA P.preservesBracket)
        T j b hb hs ha x hx t)
  have hvanish := G.vanishes_on_kernel_of_enveloping_generation q S hspan horth
  obtain ⟨H, hH, _⟩ := G.exists_descendedForm q hq hvanish
  exact ⟨H, fun v w h ↦ (hH v w).trans (hG v w h)⟩

set_option maxHeartbeats 950000 in
/-- If the compact types of a generating set survive the comparison
injectively on multiplicities, symmetrizing the comparison pairing gives
a single invariant form on the image. -/
theorem exists_hermitianForm_on_image_of_compactGenerators
    {W X : Representations.{u} P.pairCoordinates}
    (hred : IsLinearlyReductive.{u} A) (a : W ⟶ X) (f : W ⟶ (D).obj (op W))
    (hker : ∀ x : W.V, linearMap a x = 0 → linearMap f x = 0)
    (hgen : P.ComparisonGeneratedByCompactTypes hreal hA a) :
    ∃ H : (intertwinerImage a).InvariantHermitianForm γ,
      ∀ v w : W.V,
        conj (restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f v) w) =
          restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f w) v →
        H.toForm (linearMap (intertwinerToImage a) v) (linearMap (intertwinerToImage a) w) =
          restrictedHermitianEvaluation W γ hA P.preservesBracket (linearMap f w) v := by
  obtain ⟨S, hspan, hS⟩ := hgen
  apply exists_hermitianForm_on_image_of_generators γ hA P.preservesBracket a f hker S hspan
  intro v hv x hx
  obtain ⟨T, hfin, j, b, t, rfl, hb, hs, ha⟩ := hS v hv
  letI := hfin
  exact P.compactGenerator_pairing_zero hreal hA hred a f T j b hb hs ha x hx t

set_option maxHeartbeats 950000 in
/-- Suppose a compact type occurs in every nonzero submodule of the
target of a comparison, and an irreducible submodule contains its full
multiplicity. If the target is the restricted Hermitian dual of the
source, the image of every nonzero comparison is that irreducible module. -/
theorem exists_comparisonImageIso_of_compactType_detection
    {W V X : Representations.{u} P.pairCoordinates}
    (f : W ⟶ V) (hf : f ≠ 0) (e : (D).obj (op W) ≅ V)
    (i : X ⟶ V) (hi : Function.Injective (linearMap i)) (hX : X.IsIrreducible)
    (hred : IsLinearlyReductive.{u} A)
    (l : WithConv (A →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l 1 = 1)
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (b : T.InvariantHermitianForm γK) (hb : b.toForm.Nondegenerate)
    (hfull : Function.Surjective (fun j : T ⟶ (R).obj X ↦ j ≫ (R).map i))
    (hdetect : ∀ (Y : Representations.{u} P.pairCoordinates) (j : Y ⟶ V),
      Function.Injective (linearMap j) → j ≠ 0 → ∃ k : T ⟶ (R).obj Y, k ≠ 0) :
    Nonempty (intertwinerImage f ≅ X) := by
  let C := (linearImage i).quotientGK
  let p : V ⟶ C := cokernelProjection i
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hA) hred T
  letI : Epi ((R).map p) := epi_of_surjective _ (cokernelProjection_surjective i)
  have hnone (j : T ⟶ (R).obj C) : j = 0 := by
    obtain ⟨k, hk⟩ := Projective.factors j ((R).map p)
    obtain ⟨k₀, rfl⟩ := hfull k
    rw [← hk, Category.assoc, ← Functor.map_comp, comp_cokernelProjection, Functor.map_zero,
      Limits.comp_zero]
  have hzero : f ≫ p = 0 := by
    by_contra hfp
    let a := f ≫ p
    let aD := (D).map a.op ≫ e.hom
    have haD : aD ≠ 0 := by
      intro hz
      apply hfp
      apply hom_ext
      ext x
      change linearMap a x = 0
      by_contra hx
      let M := conjugateModule C γ hA
      have hx' : ConjugateSpace.of C.V (linearMap a x) ≠ 0 := by simpa using hx
      obtain ⟨v, hv⟩ := exists_restrictedDual_evaluation_ne_zero M.coaction hA l hl h₁ hx'
      have h₀ : linearMap aD v = 0 := by
        have h := congrArg (fun k : (D).obj (op C) ⟶ V ↦ linearMap k v) hz
        change linearMap aD v = 0 at h
        exact h
      have h₁ : linearMap e.hom (linearMap ((D).map a.op) v) = 0 := h₀
      have hval : linearMap ((D).map a.op) v = 0 :=
        (injective_of_mono e.hom) (h₁.trans (linearMap e.hom).map_zero.symm)
      apply hv
      change restrictedHermitianEvaluation C γ hA P.preservesBracket v (linearMap a x) = 0
      let evW := restrictedHermitianEvaluation W γ hA P.preservesBracket
      have he := restrictedHermitianDualFunctor_evaluation γ hA P.preservesBracket a v x
      have hvanish : evW (linearMap ((D).map a.op) v) = 0 :=
        (congrArg evW hval).trans evW.map_zero
      exact he.symm.trans (LinearMap.congr_fun hvanish x)
    let J := intertwinerImage aD
    let j : J ⟶ V := ofMap (linearImage aD).inclusion (linearImage aD).inclusion_intertwines
    have hj : j ≠ 0 := by
      intro hj₀
      apply haD
      change intertwinerToImage aD ≫ j = 0
      rw [hj₀, Limits.comp_zero]
    obtain ⟨k, hk⟩ := hdetect J j Subtype.val_injective hj
    let pD := intertwinerToImage aD
    letI : Epi ((R).map pD) := epi_of_surjective _ (intertwinerToImage_surjective aD)
    obtain ⟨k', hk'⟩ := Projective.factors k ((R).map pD)
    let hK := P.compactLiePair_preservesBracket hA
    let d := restrictedHermitianDual_restrictLieNatIso γ P.k.incl Subtype.val_injective
      (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA) P.compactLieConjugation
      (fun _ ↦ rfl) hA P.preservesBracket hK
    let u := k' ≫ d.hom.app (op C)
    have hu : u ≠ 0 := by
      intro hu₀
      have hk₀ : k' = 0 := (cancel_mono (d.hom.app (op C))).mp (by simpa [u] using hu₀)
      exact hk (by rw [← hk', hk₀, Limits.zero_comp])
    let bT := T.finiteInvariantHermitianDualIso γK hA hK b hb
    exact hu (vanishing_on_hermitian_dual γK hA hK hT bT hnone u)
  have hr : (linearMap f).range ≤ (linearMap i).range := by
    rw [← ker_cokernelProjection i, LinearMap.range_le_ker_iff]
    exact congrArg linearMap hzero
  obtain ⟨q, hq⟩ := exists_factor_of_range_le i hi f hr
  have hq₀ : q ≠ 0 := by
    intro hz
    exact hf (by rw [← hq, hz, Limits.zero_comp])
  have hqs := surjective_of_nonzero_of_irreducible _ hX hq₀
  obtain ⟨eJ, _⟩ := exists_intertwinerImageIso_of_factorization q (𝟙 X) i hqs hi
  have hident : Function.Injective (linearMap (intertwinerToImage (𝟙 X))) := by
    apply LinearMap.ker_eq_bot.mp
    rw [ker_intertwinerToImage, linearMap_id, LinearMap.ker_id]
  exact ⟨(by simpa only [Category.id_comp, hq] using eJ : intertwinerImage f ≅ intertwinerImage (𝟙 X)) ≪≫
    (isoOfBijective _ ⟨hident, intertwinerToImage_surjective (𝟙 X)⟩).symm⟩

/-- A selected quotient of a submodule is already embedded in the
ambient module if the distinguishing compact type detects all nonzero
submodules and its multiplicity survives the selected quotient. -/
theorem injective_selectedQuotient_of_compactType_detection
    {V S X : Representations.{u} P.pairCoordinates} (i : S ⟶ V) (hi : Function.Injective (linearMap i))
    (q : S ⟶ X) (T : Representations.{u} (P.compactLiePair hA))
    (hq : Function.Injective (fun j : T ⟶ (R).obj S ↦ j ≫ (R).map q))
    (hdetect : ∀ (Y : Representations.{u} P.pairCoordinates) (j : Y ⟶ V),
      Function.Injective (linearMap j) → j ≠ 0 → ∃ k : T ⟶ (R).obj Y, k ≠ 0) :
    Function.Injective (linearMap q) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  let K := (linearKernel q).asGK
  let k : K ⟶ S := kernelInclusion q
  by_contra hx₀
  simp only [Submodule.mem_bot] at hx₀
  have hki : k ≫ i ≠ 0 := by
    intro hz
    rw [← range_kernelInclusion q] at hx
    obtain ⟨y, hy⟩ := hx
    apply hx₀
    apply hi
    change linearMap i x = linearMap i 0
    rw [← hy, map_zero]
    exact LinearMap.congr_fun (congrArg linearMap hz) y
  obtain ⟨u, hu⟩ := hdetect K (k ≫ i) (hi.comp (kernelInclusion_injective q)) hki
  have huk : u ≫ (R).map k = 0 := hq (by
    change (u ≫ (R).map k) ≫ (R).map q = (0 : T ⟶ (R).obj S) ≫ (R).map q
    rw [Category.assoc, ← Functor.map_comp, kernelInclusion_comp, Functor.map_zero, Limits.comp_zero,
      Limits.zero_comp])
  letI : Mono ((R).map k) := mono_of_injective _ (kernelInclusion_injective q)
  exact hu ((cancel_mono ((R).map k)).mp (by simpa using huk))

end ClassicalFPP.CartanPair
