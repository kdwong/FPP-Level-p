import ClassicalFPP.ParabolicCompactInducedGradedPair

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.Comodule TauCeti.UniversalEnvelopingAlgebra Module

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p k : LieSubalgebra ℂ g) {Q : GKCoordinates B g} [Q.Presentation] (Pp : GKCoordinates B p) [Pp.Presentation] (M : GKCoordinates B k) [M.Presentation]
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hPp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hpa : (p.incl.toLinearMap.rTensor B).comp Pp.adjoint.coact = Q.adjoint.coact.comp p.incl.toLinearMap)
  (hpi : p.incl.comp Pp.inclusion = Q.inclusion)
  (hka : (k.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp k.incl.toLinearMap)
  (hki : k.incl.comp M.inclusion = Q.inclusion)
  (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
    ⁅Q.inclusion t, x⁆)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} M)

local notation "X" => (lieInductionFunctor k Q M hQ hka hki hQd).obj T
local notation "Ind" => compactLieInducedModule k T.action
local notation "Xₚ" => (restrictLieFunctor p.incl hpi hpa).obj X
local notation:max "S" n:arg => parabolicInducedStableSubmodule p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation:max "G" n:arg => compactLieInducedFiltration k T.action n
local notation:max "F" n:arg => parabolicInducedFiltration p k T.action n
local notation:max "Y" n:arg => parabolicInducedGradedPair p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation:max "π" n:arg => parabolicInducedGradedMap p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation "gen" => compactLieInducedGenerator k T.action

variable (L : GKCoordinates B (k.comap p.incl)) [L.Presentation]
  (hci : (k.comap p.incl).incl.comp L.inclusion = Pp.inclusion)
  (hca : ((k.comap p.incl).incl.toLinearMap.rTensor B).comp L.adjoint.coact = Pp.adjoint.coact.comp (k.comap p.incl).incl.toLinearMap)

local notation "R" => restrictLieFunctor (k.comap p.incl).incl hci hca
local notation:max "S₀" n:arg => (R).obj (S n).asGK

/-- The ordinary filtration term, inside the saturated term, is preserved
by the compact parabolic and by the original fine compact group. -/
def ordinaryTermInSaturation (n : ℕ) : (S₀ n).StableSubmodule := by
  let j : (S n).asGK.V →ₗ[ℂ] Ind := (S n).inclusion
  let C := subcomoduleOfAlgebraicPoints hB (S₀ n).coaction ((G n).comap j) (by
    intro q x hx
    change j (atPoint q (S₀ n).coaction x) ∈ G n
    have hj : j (atPoint q (S₀ n).coaction x) = atPoint q (X).coaction (j x) := by
      have hc : (S₀ n).coaction = (S n).asGK.coaction :=
        inflate_coaction (k.comap p.incl).incl hci hca (S n).asGK
      have hx' : (Xₚ).coaction = (X).coaction := inflate_coaction p.incl hpi hpa X
      rw [hc, ← hx']
      exact (atPoint_natural q j (S n).inclusion_intertwines.2.symm x).symm
    rw [hj]
    exact atPoint_preserves_inducedFiltration k M hQ hka hki hQd hB T q n _ hx)
  refine ⟨C, fun z v hv ↦ ?_⟩
  let z₀ : k := ⟨z.val.val, z.property⟩
  change UniversalEnvelopingAlgebra.ι ℂ (k.incl z₀) • j v ∈ G n
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ k.incl z₀]
  exact compactEnveloping_preserves_compactLieInducedFiltration k T.action n _ _ hv

local notation:max "W₀" n:arg =>
  ordinaryTermInSaturation p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n

private def ordinaryTermToGraded (n : ℕ) : (W₀ n).asGK ⟶ (R).obj (Y n) :=
  ofMap (W₀ n).inclusion (W₀ n).inclusion_intertwines ≫ (R).map (π n)

/-- The inducing coefficient is the image of the ordinary term in the
actual graded joint module, restricted to the compact parabolic. -/
abbrev parabolicInducedGradedCoefficient (n : ℕ) :=
  (linearImage (ordinaryTermToGraded p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n)).asGK

local notation:max "W" n:arg =>
  parabolicInducedGradedCoefficient p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n

/-- Inclusion of the actual graded inducing coefficient. -/
def parabolicInducedGradedCoefficientInclusion (n : ℕ) : W n ⟶ (R).obj (Y n) :=
  let image := linearImage (ordinaryTermToGraded p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n)
  ofMap image.inclusion image.inclusion_intertwines

local notation:max "f" n:arg =>
  parabolicInducedGradedCoefficientInclusion p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n

theorem finite_parabolicInducedGradedCoefficient [FiniteDimensional ℂ g]
    [FiniteDimensional ℂ T.V] (n : ℕ) : FiniteDimensional ℂ (W n).V := by
  letI : FiniteDimensional ℂ (G n) := finite_compactLieInducedFiltration k M hQ hB T n
  let j : (W₀ n).asGK.V →ₗ[ℂ] G n :=
    ((S n).inclusion.comp (W₀ n).inclusion).codRestrict (G n) (fun w ↦ w.property)
  letI : FiniteDimensional ℂ (W₀ n).asGK.V :=
    Module.Finite.of_injective j (fun a b h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun x : G n ↦ x.val) h)))
  let m := ordinaryTermToGraded p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n
  let _ := (W₀ n).asGK.coaction
  let _ := ((R).obj (Y n)).coaction
  exact TauCeti.Comodule.Hom.range_finite (toComoduleHom (morphism_intertwines m))

section OrderedBasis

variable {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  (A : Submodule ℂ p) (hA : IsCompl A (k.comap p.incl).toSubmodule) (bA : Basis I ℂ A) (bc : Basis K ℂ (k.comap p.incl))
  (V : Submodule ℂ g) (bV : Basis J ℂ V)
  (E : ((lieInductionFunctor k Q M hQ hka hki hQd).obj T).V ≃ₗ[ℂ]
    (((I →₀ ℕ) × (J →₀ ℕ)) →₀ T.V))

local notation:max "monP" a:arg => pbwMonomial ℂ p (fun i ↦ (bA i : p))
  (Multiset.sort (Finsupp.toMultiset a) (· ≤ ·))
local notation:max "monV" b:arg => pbwMonomial ℂ g (fun j ↦ (bV j : g))
  (Multiset.sort (Finsupp.toMultiset b) (· ≤ ·))
local notation "δ" => (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree)

variable (he : ∀ (a : I →₀ ℕ) (b : J →₀ ℕ) (v : T.V),
    E ((TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl
      (pbwMonomial ℂ p (fun i ↦ (bA i : p)) (a.toMultiset.sort (· ≤ ·))) *
      pbwMonomial ℂ g (fun j ↦ (bV j : g)) (b.toMultiset.sort (· ≤ ·))) •
        compactLieInducedGenerator k T.action v) = Finsupp.single (a, b) v)
  (hdeg : ∀ n x, x ∈ compactLieInducedFiltration k T.action n ↔
    ∀ ab ∈ (E x).support, ab.1.degree + ab.2.degree ≤ n)

local notation "hF" => parabolicInducedFiltration_eq_twoBlockSupport p k T.action A bA hA bc V bV E he hdeg
local notation:max "e" n:arg => parabolicInducedGradedCoordinates p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n

private theorem enveloping_on_gradedProjection (n : ℕ) (a : U p)
    (x : (S n).asGK.V) (y : (S n).asGK.V)
    (hy : y.val = inc p.incl a • (show Ind from x.val)) :
    UniversalEnvelopingAlgebra.lift ℂ (Y n).action a (linearMap (π n) x) =
      linearMap (π n) y := by
  let ι := (S n).inclusion
  have ht : UniversalEnvelopingAlgebra.lift ℂ (Xₚ).action =
      (UniversalEnvelopingAlgebra.lift ℂ (X).action).comp (inc p.incl) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro z
    change UniversalEnvelopingAlgebra.lift ℂ (Xₚ).action (UniversalEnvelopingAlgebra.ι ℂ z) =
      ((UniversalEnvelopingAlgebra.lift ℂ (X).action).comp (inc p.incl))
        (UniversalEnvelopingAlgebra.ι ℂ z)
    rw [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hz : UniversalEnvelopingAlgebra.lift ℂ (S n).asGK.action a x = y := by
    apply (show Function.Injective ι from Subtype.val_injective)
    rw [enveloping_action_natural ι (S n).inclusion_intertwines.1, ht]
    exact (lift_induced_action k M hQ hka hki hQd T (inc p.incl a) x.val).trans hy.symm
  rw [← enveloping_action_natural (linearMap (π n)) (morphism_intertwines (π n)).1, hz]

private theorem coefficientInclusion_mem_image (n : ℕ) (w : (W n).V) :
    ∃ x : (S n).asGK.V, x.val ∈ G n ∧ linearMap (π n) x = linearMap (f n) w := by
  let m := ordinaryTermToGraded p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n
  let _ := (W₀ n).asGK.coaction
  let _ := ((R).obj (Y n)).coaction
  have hw : w.val ∈ (linearImage m).carrier := w.property
  have hf := (TauCeti.Comodule.Hom.mem_range
    («f» := toComoduleHom (morphism_intertwines m)) (n := w.val)).mp hw
  obtain ⟨z, hz⟩ := hf
  exact ⟨z.val, z.property, hz⟩

private theorem mem_coefficientInclusion_of_ordinary (n : ℕ) (x : (S n).asGK.V)
    (hx : x.val ∈ G n) : ∃ w : (W n).V, linearMap (f n) w = linearMap (π n) x := by
  let m := ordinaryTermToGraded p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n
  let _ := (W₀ n).asGK.coaction
  let _ := ((R).obj (Y n)).coaction
  have hx' : linearMap (π n) x ∈ (linearImage m).carrier :=
    (TauCeti.Comodule.Hom.mem_range
      («f» := toComoduleHom (morphism_intertwines m))).mpr ⟨⟨x, hx⟩, rfl⟩
  exact ⟨⟨linearMap (π n) x, hx'⟩, rfl⟩

variable (hder : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Pp.adjoint.coact x) =
  ⁅Pp.inclusion t, x⁆)

/-- Every actual graded quotient of the restricted ambient induction
is induced from its finite coefficient at the compact parabolic. -/
def parabolicInducedGradedIso (n : ℕ) :
    (lieInductionFunctor (k.comap p.incl) Pp L hPp hca hci hder).obj (W n) ≅ Y n := by
  classical
  let Jₙ := {b : J →₀ ℕ // b.degree = n}
  let Z₀ := {ab : (I →₀ ℕ) × (J →₀ ℕ) | ab.1 = 0 ∧ δ ab = n}
  let Z₁ := {ab : (I →₀ ℕ) × (J →₀ ℕ) | δ ab = n}
  let i₀ : Z₀ ≃ Jₙ :=
    { toFun := fun b ↦ ⟨b.val.2, b.property.2⟩
      invFun := fun b ↦ ⟨(0, b.val), rfl, b.property⟩
      left_inv := fun b ↦ Subtype.ext (Prod.ext b.property.1.symm rfl)
      right_inv := fun _ ↦ rfl }
  let i₁ : Z₁ ≃ ((I →₀ ℕ) × Jₙ) :=
    { toFun := fun z ↦ (z.val.1, ⟨z.val.2, z.property⟩)
      invFun := fun z ↦ ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun z ↦ Subtype.ext (Prod.eta _)
      right_inv := fun z ↦ Prod.ext rfl (Subtype.ext rfl) }
  let C : (W n).V →ₗ[ℂ] (((I →₀ ℕ) × (J →₀ ℕ)) →₀ T.V) :=
    (finsuppDegreePiece (k := ℂ) (V := T.V) δ n).subtype.comp
      ((e n).toLinearMap.comp (linearMap (f n)))
  have hC (w : (W n).V) (x : (S n).asGK.V)
      (hw : linearMap (f n) w = linearMap (π n) x) :
      C w = finsuppDegreeProjection (k := ℂ) δ n (E x.val) := by
    change ((e n) (linearMap (f n) w)).val = _
    rw [hw]
    exact parabolicInducedGradedCoordinates_projection p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n x
  have hr : LinearMap.range C = Finsupp.supported T.V ℂ Z₀ := by
    rw [← parabolicInducedCoefficient_image k T.action E hdeg n]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx, h⟩ := coefficientInclusion_mem_image p k Pp M hQ hPp hpa hpi hka hki hQd hB
        T L hci hca n w
      exact ⟨x.val, hx, (hC w x h.symm).symm⟩
    · rintro ⟨x, hx, rfl⟩
      let x₀ : (S n).asGK.V := ⟨x, inducedFiltration_le_parabolicInducedFiltration p k T.action n hx⟩
      obtain ⟨w, hw⟩ := mem_coefficientInclusion_of_ordinary p k Pp M hQ hPp hpa hpi hka hki hQd hB
        T L hci hca n x₀ hx
      exact ⟨w, hC w x₀ hw⟩
  have hCinj : Function.Injective C := by
    intro u v h
    exact Subtype.ext ((e n).injective (Subtype.ext h))
  let D₀ := (LinearEquiv.ofInjective C hCinj).trans (LinearEquiv.ofEq _ _ hr)
  let e₀ := D₀.trans ((Finsupp.supportedEquivFinsupp («R» := ℂ) Z₀).trans (Finsupp.domLCongr i₀))
  let e₁ := (e n).trans ((Finsupp.supportedEquivFinsupp («R» := ℂ) Z₁).trans (Finsupp.domLCongr i₁))
  apply inducedIsoOfProductPBW (k.comap p.incl) Pp L hPp hca hci hder A hA bA bc (W n) (Y n) (f n) e₀ e₁
  intro a b v
  have hg : monV b.val • gen v ∈ G n := by
    refine Submodule.subset_span ⟨monV b.val, ?_, v, rfl⟩
    simpa only [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, b.property] using
      pbwMonomial_mem_pbwFiltration ℂ g (fun j ↦ (bV j : g)) (b.val.toMultiset.sort (· ≤ ·))
  let x : (S n).asGK.V :=
    ⟨monV b.val • gen v, inducedFiltration_le_parabolicInducedFiltration p k T.action n hg⟩
  obtain ⟨w, hw⟩ := mem_coefficientInclusion_of_ordinary p k Pp M hQ hPp hpa hpi hka hki hQd hB
    T L hci hca n x hg
  have ex : E x.val = Finsupp.single (0, b.val) v := by
    simpa only [pbwMonomial_nil, Finsupp.toMultiset_zero, Multiset.sort_zero, map_one, one_mul] using
      he 0 b.val v
  have hproj (α : I →₀ ℕ) :
      finsuppDegreeProjection (k := ℂ) δ n (Finsupp.single (α, b.val) v) =
        Finsupp.single (α, b.val) v := by
    apply finsuppDegreeProjection_of_mem_piece (k := ℂ) δ
    exact Finsupp.single_mem_supported ℂ v b.property
  have hx : C w = Finsupp.single (0, b.val) v := by rw [hC w x hw, ex, hproj]
  let t₀ : Z₀ := ⟨(0, b.val), rfl, b.property⟩
  have hD₀ : D₀ w = (Finsupp.supportedEquivFinsupp («R» := ℂ) Z₀).symm
      (Finsupp.single t₀ v) := by
    apply Subtype.ext
    exact hx.trans (Finsupp.supportedEquivFinsupp_symm_single («R» := ℂ) Z₀ t₀ v).symm
  have hw₀ : w = e₀.symm (Finsupp.single b v) := by
    apply e₀.injective
    rw [e₀.apply_symm_apply]
    change (Finsupp.domLCongr («R» := ℂ) i₀)
      ((Finsupp.supportedEquivFinsupp («R» := ℂ) Z₀) (D₀ w)) = _
    rw [hD₀, LinearEquiv.apply_symm_apply]
    exact Finsupp.domLCongr_single i₀ t₀ v
  let y : (S n).asGK.V := ⟨inc p.incl (monP a) • (show Ind from x.val),
    parabolicInducedFiltration_stable p k T.action n (monP a) x.property⟩
  rw [← hw₀, hw, enveloping_on_gradedProjection p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
    (monP a) x y rfl]
  let t₁ : Z₁ := ⟨(a, b.val), b.property⟩
  have hy : (e n) (linearMap (π n) y) = (Finsupp.supportedEquivFinsupp («R» := ℂ) Z₁).symm
      (Finsupp.single t₁ v) := by
    apply Subtype.ext
    refine (parabolicInducedGradedCoordinates_projection
      p k Pp M hQ hPp hpa hpi hka hki hQd hB T E hF n y).trans
        (Eq.trans ?_ (Finsupp.supportedEquivFinsupp_symm_single («R» := ℂ) Z₁ t₁ v).symm)
    change finsuppDegreeProjection (k := ℂ) δ n (E (inc p.incl (monP a) • (monV b.val • gen v))) =
      Finsupp.single (a, b.val) v
    rw [← mul_smul, he, hproj]
  change (Finsupp.domLCongr («R» := ℂ) i₁) ((Finsupp.supportedEquivFinsupp («R» := ℂ) Z₁)
    ((e n) (linearMap (π n) y))) = _
  rw [hy, LinearEquiv.apply_symm_apply]
  exact Finsupp.domLCongr_single i₁ t₁ v

end OrderedBasis

end ClassicalFPP.RationalInduction
