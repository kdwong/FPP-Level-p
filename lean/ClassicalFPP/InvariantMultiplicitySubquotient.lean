import ClassicalFPP.InvariantCycleMultiplicityComparison
import ClassicalFPP.SectionThreeRealization

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u v w

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {T : Type v} [AddCommGroup T] [Module ℂ T]
  (c : TauCeti.Comodule ℂ A T) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hA : AlgebraicPointsSeparate A)

local notation "K" => fixedEnvelopingSubalgebra P.adjoint hP
local notation:max "M" X:arg => @Hom ℂ A T (Langlands.HarishChandra.GK.V X) _ _ _ _ _ _ c _ _ (Representations.coaction X)
local notation:max "act" X:arg a:arg => fixedEnveloping_compactHomEnd c hP hA X a

/-- Pair morphisms intertwine the fixed enveloping actions on compact
multiplicity spaces. -/
theorem fixedEnveloping_compactHomEnd_postcompose
    {X Y : Representations.{u} P} (q : X ⟶ Y) (a : K) (f : M X) :
    letI := c; letI := X.coaction; letI := Y.coaction
    (toComoduleHom (morphism_intertwines q)).comp (act X a f) =
      act Y a ((toComoduleHom (morphism_intertwines q)).comp f) := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  apply Hom.ext
  intro t
  exact enveloping_action_natural (linearMap q) (morphism_intertwines q).1 a.val (f t)

variable [FiniteDimensional ℂ T] [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  (X : Representations.{u} P)

variable {B l : Type u} {U : Type w} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (d : TauCeti.Comodule ℂ B U) (hL : EnvelopingCoaction.PreservesBracket L.adjoint)
  (hB : AlgebraicPointsSeparate B)

local notation "K₀" => fixedEnvelopingSubalgebra L.adjoint hL
local notation:max "N" Z:arg => @Hom ℂ B U (Langlands.HarishChandra.GK.V Z) _ _ _ _ _ _ d _ _ (Representations.coaction Z)
local notation:max "act₀" Z:arg a:arg => fixedEnveloping_compactHomEnd d hL hB Z a

/-- On the compact multiplicity spaces of a subquotient, both maps
are bijective if the multiplicity survives and the ambient invariant
action transported to the containing module is simple. -/
theorem compactMultiplicityMaps_bijective_of_invariantComparison
    (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : Module.Finite ℂ (M X))
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (hred : IsLinearlyReductive.{u} B) (μ : K → K₀)
    {Z Z' : Representations.{u} L} (e : M X ≃ₗ[ℂ] N Z)
    (he : ∀ a f, e (act X a f) = act₀ Z (μ a) (e f))
    {W : Representations.{u} L} (i : W ⟶ Z) (q : W ⟶ Z')
    (hi : Function.Injective (linearMap i)) (hq : Function.Surjective (linearMap q))
    (hocc : ∃ f : N Z', f ≠ 0) :
    letI := d; letI := W.coaction; letI := Z.coaction; letI := Z'.coaction
    Function.Bijective (postcompose (U := U) (toComoduleHom (morphism_intertwines i))) ∧
      Function.Bijective (postcompose (U := U) (toComoduleHom (morphism_intertwines q))) := by
  letI := c
  letI := X.coaction
  letI := d
  letI := W.coaction
  letI := Z.coaction
  letI := Z'.coaction
  letI : AddCommGroup (N W) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (N Z') := Module.addCommMonoidToAddCommGroup ℂ
  let j : N W →ₗ[ℂ] N Z := postcompose (toComoduleHom (morphism_intertwines i))
  let p : N W →ₗ[ℂ] N Z' := postcompose (toComoduleHom (morphism_intertwines q))
  let j' := e.symm.toLinearMap.comp j
  have hj : Function.Injective j := postcompose_injective _ hi
  have hp : Function.Surjective p := postcompose_surjective hred _ hq
  obtain ⟨y, hy⟩ := hocc
  obtain ⟨w, hw⟩ := hp y
  have hj₀ (a : K) (w : N W) :
      j' (act₀ W (μ a) w) = act X a (j' w) := by
    apply e.injective
    change e (e.symm (j (act₀ W (μ a) w))) = e (act X a (e.symm (j w)))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    exact fixedEnveloping_compactHomEnd_postcompose d hL hB i (μ a) w
  obtain ⟨hj's, hpi⟩ := multiplicityMaps_bijective_of_invariant_cycle_quotient
    c hP hA X E hconn hX hfin hs
    (fun a ↦ act₀ W (μ a)) (fun a ↦ act₀ Z' (μ a)) j' (e.symm.injective.comp hj)
    p ⟨w, hw.symm ▸ hy⟩ hj₀
    (fun a w ↦ fixedEnveloping_compactHomEnd_postcompose d hL hB q (μ a) w)
  have hjs : Function.Surjective j := by
    intro f
    obtain ⟨z, hz⟩ := hj's (e.symm f)
    exact ⟨z, e.symm.injective hz⟩
  exact ⟨⟨hj, hjs⟩, ⟨hpi, hp⟩⟩

/-- If the smaller algebra already acts simply on the compact multiplicity
space, passage to an occurring subquotient gives an equivalence for the
entire fixed enveloping algebra. -/
theorem fullInvariantMultiplicityEquiv_of_pairSubquotient
    (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : Module.Finite ℂ (M X))
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (hred : IsLinearlyReductive.{u} B) (μ : K → K₀)
    {Z Z' : Representations.{u} L} (e : M X ≃ₗ[ℂ] N Z)
    (he : ∀ a f, e (act X a f) = act₀ Z (μ a) (e f))
    (hsub : Representations.IsSubquotient Z' Z) (hocc : ∃ f : N Z', f ≠ 0) :
    ∃ L : N Z ≃ₗ[ℂ] N Z', ∀ b f, L (act₀ Z b f) = act₀ Z' b (L f) := by
  obtain ⟨W, i, q, hi, hq⟩ := hsub
  letI := d
  letI := W.coaction
  letI := Z.coaction
  letI := Z'.coaction
  let j : N W →ₗ[ℂ] N Z := postcompose (toComoduleHom (morphism_intertwines i))
  let p : N W →ₗ[ℂ] N Z' := postcompose (toComoduleHom (morphism_intertwines q))
  obtain ⟨hj, hp⟩ := compactMultiplicityMaps_bijective_of_invariantComparison
    c hP hA X d hL hB E hconn hX hfin hs hred μ e he i q hi hq hocc
  let J := LinearEquiv.ofBijective j hj
  let F := LinearEquiv.ofBijective p hp
  refine ⟨J.symm.trans F, ?_⟩
  intro b f
  obtain ⟨z, rfl⟩ := J.surjective f
  have hjb : j (act₀ W b z) = act₀ Z b (j z) :=
    fixedEnveloping_compactHomEnd_postcompose d hL hB i b z
  change p (J.symm (act₀ Z b (j z))) = act₀ Z' b (p (J.symm (j z)))
  rw [← hjb]
  change p (J.symm (J (act₀ W b z))) = act₀ Z' b (p (J.symm (J z)))
  simp only [LinearEquiv.symm_apply_apply]
  exact fixedEnveloping_compactHomEnd_postcompose d hL hB q b z

/-- A nonzero compact multiplicity in a subquotient retains the full
multiplicity space when the invariant action there is transported from
an irreducible ambient joint module. -/
theorem invariantMultiplicityEquiv_of_pairSubquotient
    (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : Module.Finite ℂ (M X))
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (hred : IsLinearlyReductive.{u} B) (μ : K → K₀)
    {Z Z' : Representations.{u} L} (e : M X ≃ₗ[ℂ] N Z)
    (he : ∀ a f, e (act X a f) = act₀ Z (μ a) (e f))
    (hsub : Representations.IsSubquotient Z' Z) (hocc : ∃ f : N Z', f ≠ 0) :
    ∃ e' : M X ≃ₗ[ℂ] N Z', ∀ a f, e' (act X a f) = act₀ Z' (μ a) (e' f) := by
  obtain ⟨F, hF⟩ := fullInvariantMultiplicityEquiv_of_pairSubquotient
    c hP hA X d hL hB E hconn hX hfin hs hred μ e he hsub hocc
  refine ⟨e.trans F, ?_⟩
  intro a f
  change F (e (act X a f)) = act₀ Z' (μ a) (F (e f))
  rw [he, hF]

end ClassicalFPP.Representations
