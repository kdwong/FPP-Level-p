import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.PairHermitianSymmetrization
import ClassicalFPP.SelectedGeneratorHermitianDescent
import ClassicalFPP.RestrictedHermitianDualIrreducibility
import ClassicalFPP.SelectedConstituentCommonSource

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.GKModule

universe u

section DualPairing

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {W X T : GKModule.{u} P} (γ : PairConjugation P)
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

end DualPairing

end ClassicalFPP.GKModule

namespace ClassicalFPP.CartanPair

open ClassicalFPP.GKModule

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) (hreal : P.AdjointDefinedOverReal)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation hreal
local notation "γK" => P.compactLiePairConjugation hA hreal
local notation "D" => restrictedHermitianDualFunctor γ hA P.preservesBracket

/-- The comparison is generated by compact vectors whose simple
types have injective multiplicity maps. -/
def ComparisonGeneratedByCompactTypes {W X : GKModule.{u} P.pairCoordinates}
    (a : W ⟶ X) : Prop :=
  ∃ S : Set W.V, (Submodule.span ℂ
      (Set.range fun d : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × S ↦
        UniversalEnvelopingAlgebra.lift ℂ W.action d.1 d.2) = ⊤) ∧
    ∀ v ∈ S, ∃ (T : GKModule.{u} (P.compactLiePair hA)) (_ : FiniteDimensional ℂ T.V)
      (j : T ⟶ (R).obj W) (b : T.InvariantHermitianForm γK) (t : T.V),
      linearMap j t = v ∧ b.toForm.Nondegenerate ∧
      (letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤) ∧
      (letI := T.coaction; letI := ((R).obj W).coaction; letI := ((R).obj X).coaction
       Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines ((R).map a)))))

/-- A single simple compact type with an injective multiplicity map
suffices when it generates the source. -/
theorem comparisonGeneratedByCompactTypes_of_generator
    {W X : GKModule.{u} P.pairCoordinates} (a : W ⟶ X)
    (T : GKModule.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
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

set_option maxHeartbeats 950000 in
/-- An invariant pairing induces a single Hermitian form on a quotient
generated by compact types whose multiplicities survive injectively.
The quotient form agrees with the given pairing on each pair of vectors
on which the pairing is Hermitian. -/
theorem exists_hermitianForm_on_quotient_of_compactGenerators
    {W X : GKModule.{u} P.pairCoordinates}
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
    let hK := P.compactLiePair_preservesBracket hA
    let e := restrictedHermitianDual_restrictLieNatIso γ P.k.incl Subtype.val_injective
      (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA) P.compactLieConjugation
      (fun _ ↦ rfl) hA P.preservesBracket hK
    let fG := G.toDualMorphism hA P.preservesBracket
    let fK := (R).map fG ≫ e.hom.app (op W)
    have hz := dualPairing_eq_zero_on_kernel_of_injective_multiplicity γK hA hK hred
      fK ((R).map q) j b hb hs ha x hx t
    exact (G.toDualMorphism_evaluation hA P.preservesBracket x (linearMap j t)).symm.trans
      ((restrictedHermitianDual_restrictLieNatIso_evaluation γ P.k.incl Subtype.val_injective
        (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA) P.compactLieConjugation
        (fun _ ↦ rfl) hA P.preservesBracket hK W (linearMap fG (linearMap j t)) x).symm.trans hz)
  have hvanish := G.vanishes_on_kernel_of_enveloping_generation q S hspan horth
  obtain ⟨H, hH, _⟩ := G.exists_descendedForm q hq hvanish
  exact ⟨H, fun v w h ↦ (hH v w).trans (hG v w h)⟩

set_option maxHeartbeats 950000 in
/-- If the compact types of a generating set survive the comparison
injectively on multiplicities, symmetrizing the comparison pairing gives
a single invariant form on the image. -/
theorem exists_hermitianForm_on_image_of_compactGenerators
    {W X : GKModule.{u} P.pairCoordinates}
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
  let hK := P.compactLiePair_preservesBracket hA
  let e := restrictedHermitianDual_restrictLieNatIso γ P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA) P.compactLieConjugation
    (fun _ ↦ rfl) hA P.preservesBracket hK
  let fK := (R).map f ≫ e.hom.app (op W)
  have hz := dualPairing_eq_zero_on_kernel_of_injective_multiplicity γK hA hK hred
    fK ((R).map a) j b hb hs ha x hx t
  exact (restrictedHermitianDual_restrictLieNatIso_evaluation γ P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA) P.compactLieConjugation
    (fun _ ↦ rfl) hA P.preservesBracket hK W (linearMap f (linearMap j t)) x).symm.trans hz

set_option maxHeartbeats 950000 in
/-- Suppose a compact type occurs in every nonzero submodule of the
target of a comparison, and an irreducible submodule contains its full
multiplicity. If the target is the restricted Hermitian dual of the
source, the image of every nonzero comparison is that irreducible module. -/
theorem exists_comparisonImageIso_of_compactType_detection
    {W V X : GKModule.{u} P.pairCoordinates}
    (f : W ⟶ V) (hf : f ≠ 0) (e : (D).obj (op W) ≅ V)
    (i : X ⟶ V) (hi : Function.Injective (linearMap i)) (hX : X.IsIrreducible)
    (hred : IsLinearlyReductive.{u} A)
    (l : WithConv (A →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l 1 = 1)
    (T : GKModule.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (b : T.InvariantHermitianForm γK) (hb : b.toForm.Nondegenerate)
    (hfull : Function.Surjective (fun j : T ⟶ (R).obj X ↦ j ≫ (R).map i))
    (hdetect : ∀ (Y : GKModule.{u} P.pairCoordinates) (j : Y ⟶ V),
      Function.Injective (linearMap j) → j ≠ 0 → ∃ k : T ⟶ (R).obj Y, k ≠ 0) :
    Nonempty (intertwinerImage f ≅ X) := by
  let C := (linearImage i).quotientGKModule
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
    let v := restrictedHermitianTranspose γK hA hK u
    have hv : v ≠ 0 := by
      intro hv₀
      apply hu
      apply hom_ext
      apply LinearMap.ext
      intro x
      apply restrictedHermitianEvaluation_injective ((R).obj C) γK hA hK
      apply LinearMap.ext
      intro y
      have hh := restrictedHermitianTranspose_evaluation γK hA hK u y x
      change restrictedHermitianEvaluation T γK hA hK (linearMap v y) x = _ at hh
      have hz : linearMap v y = 0 := by simp only [hv₀, linearMap_zero, LinearMap.zero_apply]
      let evT := restrictedHermitianEvaluation T γK hA hK
      have hzero : evT (linearMap v y) = 0 := (congrArg evT hz).trans evT.map_zero
      have h : star (restrictedHermitianEvaluation ((R).obj C) γK hA hK (linearMap u x) y) = 0 :=
        hh.symm.trans (LinearMap.congr_fun hzero x)
      have hx : restrictedHermitianEvaluation ((R).obj C) γK hA hK (linearMap u x) y = 0 := by
        simpa only [star_star, star_zero] using congrArg (star : ℂ → ℂ) h
      exact hx.trans (LinearMap.congr_fun
        ((restrictedHermitianEvaluation ((R).obj C) γK hA hK).map_zero) y).symm
    have hv' : v ≫ bT.inv ≠ 0 := by
      intro hh
      exact hv ((cancel_mono bT.inv).mp (by simpa using hh))
    letI : Epi (v ≫ bT.inv) := epi_of_surjective _ (surjective_of_nonzero_of_irreducible _ hT hv')
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 T) (v ≫ bT.inv)
    have hId : (𝟙 T) = 0 := by rw [← hs, hnone s, Limits.zero_comp]
    letI : Nontrivial T.V := hT.1
    obtain ⟨t, ht⟩ := exists_ne (0 : T.V)
    exact ht (LinearMap.congr_fun (congrArg linearMap hId) t)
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
    {V S X : GKModule.{u} P.pairCoordinates} (i : S ⟶ V) (hi : Function.Injective (linearMap i))
    (q : S ⟶ X) (T : GKModule.{u} (P.compactLiePair hA))
    (hq : Function.Injective (fun j : T ⟶ (R).obj S ↦ j ≫ (R).map q))
    (hdetect : ∀ (Y : GKModule.{u} P.pairCoordinates) (j : Y ⟶ V),
      Function.Injective (linearMap j) → j ≠ 0 → ∃ k : T ⟶ (R).obj Y, k ≠ 0) :
    Function.Injective (linearMap q) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  let K := (linearKernel q).asGKModule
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
