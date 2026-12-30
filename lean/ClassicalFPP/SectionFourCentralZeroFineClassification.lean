import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.ExternalFineLanglandsQuotient
import ClassicalFPP.SectionFourCentralZeroPrescribedFine
import ClassicalFPP.SectionFourZeroFineOccurrence
import ClassicalFPP.SectionThreeRealization

/-! Every occurring fine character in the all-zero central case has the
prescribed number of sign coordinates, including rank zero. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory Module Matrix LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual finite-Cartan character with sign on S and trivial
character on its complement. -/
abbrev centralSubsetSignModule {r : ℕ} (S : Finset (Fin r)) :
    Representations (zeroSignCartanPair r) :=
  zeroFineSignModule (zeroSignCartanPair r)
    (∏ i ∈ S, Multiplicative.ofAdd (Pi.single i 1))

theorem centralSubsetSignModule_coact {r : ℕ} (S : Finset (Fin r)) (z : ℂ) :
    (centralSubsetSignModule S).coact z =
      z ⊗ₜ[ℂ] ∏ i ∈ S, zeroSignCoordinate r i := by
  rw [squareOneGKModule_coact]
  congr 1
  simp only [map_prod, zeroSignCoordinate]

private theorem character_of_diagonal_basis
    {B W A : Type*} [CommRing B] [Bialgebra ℂ B]
    [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ B W) (b : Basis A ℂ W) (c : A → B)
    (hb : ∀ i, d.coact (b i) = b i ⊗ₜ[ℂ] c i)
    (v : W) (hv : v ≠ 0) (a : B) (ha : d.coact v = v ⊗ₜ[ℂ] a) :
    ∃ i, a = c i := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b.coord i v ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    ext i
    change b.coord i v = b.coord i 0
    simpa only [map_zero] using h i
  have hmap : ((b.coord i).rTensor B).comp d.coact =
      ((TensorProduct.mk ℂ ℂ B).flip (c i)).comp (b.coord i) := by
    apply b.ext
    intro j
    change (b.coord i).rTensor B (d.coact (b j)) =
      b.coord i (b j) ⊗ₜ[ℂ] c i
    rw [hb j, LinearMap.rTensor_tmul]
    by_cases hji : j = i
    · subst j
      rfl
    · have hz : b.coord i (b j) = 0 := by simp [Basis.coord_apply, hji]
      rw [hz, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  have he := LinearMap.congr_fun hmap v
  change (b.coord i).rTensor B (d.coact v) = b.coord i v ⊗ₜ[ℂ] c i at he
  rw [ha, LinearMap.rTensor_tmul] at he
  have he' := congrArg (TensorProduct.lid ℂ B) he
  change b.coord i v • a = b.coord i v • c i at he'
  refine ⟨i, ?_⟩
  have hcancel := congrArg (fun z : B ↦ (b.coord i v)⁻¹ • z) he'
  simpa only [smul_smul, inv_mul_cancel₀ hi, one_smul] using hcancel

theorem zeroExterior_coact_basis (r k : ℕ)
    (S : Set.powersetCard (Fin r) k) :
    (corestrictRationalComodule (zeroSignRestriction r).toCoalgHom
      (centralNativeCompactExterior r k)).coact
        ((Pi.basisFun ℂ (Fin r)).exteriorPower k S) =
      ((Pi.basisFun ℂ (Fin r)).exteriorPower k S) ⊗ₜ[ℂ]
        ∏ i ∈ S.val, zeroSignCoordinate r i := by
  change TensorProduct.map LinearMap.id (zeroSignRestriction r).toLinearMap
    ((centralNativeCompactExterior r k).coact
      ((Pi.basisFun ℂ (Fin r)).exteriorPower k S)) = _
  rw [centralNativeCompactExterior, exteriorPowerComodule_corestrict,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let f := Set.powersetCard.ofFinEmbEquiv.symm S
  have he := exteriorPowerComodule_ιMulti_of_character
    (corestrictRationalComodule (zeroSignRestriction r).toCoalgHom
      (centralNativeCompactDefining r)) k
    (fun a ↦ Pi.basisFun ℂ (Fin r) (f a))
    (fun a ↦ zeroSignCoordinate r (f a))
    (fun a ↦ centralNativeCompactDefining_restrict_basis r (zeroSignRestriction r)
      (zeroSignCoordinate r) (zeroSignRestriction_native_matrix r) (f a))
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, Set.powersetCard.ofFinEmbEquiv_apply,
      Set.powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.prod_map]
  exact he

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- Every fine character occurring in the prescribed exterior compact
type is isomorphic to a product of exactly k coordinate sign characters.
The statement includes rank zero and does not prescribe a character
before the dominant Langlands parameter has been chosen. -/
theorem centralZero_fine_occurrence_sign_subset {r k : ℕ} (hk : k ≤ r)
    (delta : CompactType (compactSymplecticCoordinateAlgebra r))
    (hdelta : (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (gamma : Representations (zeroSignCartanPair r))
    (hgamma : OrdinaryInduction.IsFineAt gamma 0)
    (hdim : Module.finrank ℂ gamma.V = 1)
    (hocc : (originalZeroFinePrincipalData r).FineOccurs gamma delta) :
    ∃ S : Set.powersetCard (Fin r) k, Nonempty (centralSubsetSignModule S.val ≅ gamma) := by
  letI : Nontrivial gamma.V := hgamma.2.1.1
  letI : Module.Finite ℂ gamma.V := hgamma.1
  obtain ⟨g, v, hv, hgv⟩ := groupAlgebra_exists_homogeneous gamma.coaction
  obtain ⟨f, hf, hcol⟩ := hocc
  have hfv : f v ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim w
    simp only [map_smul, hz, smul_zero, LinearMap.zero_apply]
  obtain ⟨S, hS⟩ : ∃ S : Set.powersetCard (Fin r) k,
      MonoidAlgebra.of ℂ (ZeroSignCharacters r) g =
        ∏ i ∈ S.val, zeroSignCoordinate r i := by
    cases r with
    | zero =>
      have hkzero : k = 0 := by omega
      subst k
      refine ⟨⟨∅, by simp⟩, ?_⟩
      have hg : g = 1 := Subsingleton.elim _ _
      change MonoidAlgebra.of ℂ (ZeroSignCharacters 0) g = 1
      rw [hg, map_one]
    | succ n =>
      letI := delta.action
      letI := centralNativeCompactExterior (n + 1) k
      obtain ⟨e, he⟩ := original_compact_exterior_rational_embedding hk delta hdelta
      let d := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom delta.action
      let E := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom
        (centralNativeCompactExterior (n + 1) k)
      have hd : d.coact (f v) =
          f v ⊗ₜ[ℂ] MonoidAlgebra.of ℂ (ZeroSignCharacters (n + 1)) g := by
        have h := LinearMap.congr_fun hcol v
        change d.coact (f v) = (f.rTensor (ZeroSignCoordinateAlgebra (n + 1)))
          (gamma.coact v) at h
        rw [hgv, LinearMap.rTensor_tmul] at h
        exact h
      have hE := (corestrictHom (zeroSignRestriction (n + 1)).toCoalgHom e).map_coact_apply (f v)
      change e.toLinearMap.rTensor (ZeroSignCoordinateAlgebra (n + 1))
        (d.coact (f v)) = E.coact (e (f v)) at hE
      rw [hd, LinearMap.rTensor_tmul] at hE
      apply character_of_diagonal_basis E ((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k)
        (fun S ↦ ∏ i ∈ S.val, zeroSignCoordinate (n + 1) i)
        (zeroExterior_coact_basis (n + 1) k) (e (f v)) ?_
        (MonoidAlgebra.of ℂ (ZeroSignCharacters (n + 1)) g) hE.symm
      intro hz
      exact hfv (he (hz.trans (map_zero e.toLinearMap).symm))
  rw [hS] at hgv
  let l : (centralSubsetSignModule S.val).V →ₗ[ℂ] gamma.V :=
    LinearMap.toSpanSingleton ℂ gamma.V v
  have hsource := zeroFineSignModule_fine (zeroSignCartanPair r)
    (∏ i ∈ S.val, Multiplicative.ofAdd (Pi.single i 1))
  have hl : (centralSubsetSignModule S.val).Intertwines gamma l := by
    refine ⟨?_, ?_⟩
    · intro X z
      rw [hsource.2.2, hgamma.2.2]
      simp
      exact map_zero l
    · apply LinearMap.ext
      intro z
      change ℂ at z
      change gamma.coact (z • v) =
        l.rTensor (ZeroSignCoordinateAlgebra r) ((centralSubsetSignModule S.val).coact z)
      rw [map_smul, hgv, centralSubsetSignModule_coact, LinearMap.rTensor_tmul]
      rfl
  let F := Representations.ofMap l hl
  have hF : F ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun (congrArg Representations.linearMap h) (1 : ℂ)
    change (1 : ℂ) • v = 0 at hz
    apply hv
    exact (one_smul ℂ v).symm.trans hz
  exact ⟨S, ⟨SectionThree.irreduciblePairComparisonIso hsource.2.1 hgamma.2.1 F hF⟩⟩

section Coefficient
variable {A B g t : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing t] [LieAlgebra ℂ t]
  {P : GKCoordinates A g} [P.Presentation] {T : GKCoordinates B t} [T.Presentation]

private theorem surjection_of_coefficient_iso
    (L : Representations.{0} T ⥤ Representations.{0} P)
    {Z Z' : Representations.{0} T} (e : Z' ≅ Z) (Y : Representations.{0} P)
    (hq : ∃ q : L.obj Z ⟶ Y, Function.Surjective (Representations.linearMap q)) :
    ∃ q : L.obj Z' ⟶ Y, Function.Surjective (Representations.linearMap q) := by
  obtain ⟨q,hq⟩ := hq
  let a := L.mapIso e
  refine ⟨a.hom ≫ q,?_⟩
  have h : Function.Surjective (Representations.linearMap a.hom) := by
    intro v
    refine ⟨Representations.linearMap a.inv v,?_⟩
    exact LinearMap.congr_fun (congrArg Representations.linearMap a.inv_hom_id) v
  exact hq.comp h

private theorem change_of_iso_of_functorial
    (G : Representations.{0} T → Representations.{0} P)
    (hG : ∃ L : Representations.{0} T ⥤ Representations.{0} P, L.obj = G)
    {Z Z' : Representations.{0} T} (e : Z' ≅ Z) (Y : Representations.{0} P)
    (hq : ∃ q : G Z ⟶ Y, Function.Surjective (Representations.linearMap q)) :
    ∃ q : G Z' ⟶ Y, Function.Surjective (Representations.linearMap q) := by
  obtain ⟨L,rfl⟩ := hG
  exact surjection_of_coefficient_iso L e Y hq

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

private theorem fine_functorial {r : ℕ}
    (N : OrdinaryInduction.ZeroFinePrincipalData r T)
    (ν : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ L : Representations.{0} T ⥤
        Representations.{0} (originalSymplecticCartanPair r).pairCoordinates,
      L.obj = fun Z ↦ N.principal Z ν :=
  ⟨N.induction.parameterFunctor (N.split.character ν)
    (originalSymplecticCartanPair r).preservesBracket, rfl⟩

attribute [local irreducible] OrdinaryInduction.ZeroFinePrincipalData.principal

private theorem change_fine_character {r : ℕ}
    (N : OrdinaryInduction.ZeroFinePrincipalData r T)
    (ν : Module.Dual ℂ (Fin r → ℂ)) {Z Z' : Representations.{0} T} (e : Z' ≅ Z)
    (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (hq : ∃ q : N.principal Z ν ⟶ Y, Function.Surjective (Representations.linearMap q)) :
    ∃ q : N.principal Z' ν ⟶ Y, Function.Surjective (Representations.linearMap q) :=
  change_of_iso_of_functorial (P := (originalSymplecticCartanPair r).pairCoordinates)
    (T := T) (fun W ↦ N.principal W ν) (fine_functorial N ν) e Y hq

end Coefficient

/-- The all-zero-content case has exactly k actual sign lines and r-k
trivial lines in a principal series surjecting onto the SAME prescribed
representation. Its actual split parameters are real, ordered and
nonnegative, with the original absolute infinitesimal spectrum. -/
theorem centralZero_exists_prescribed_sign_quotient {r k : ℕ} (hk : k ≤ r)
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (mu : Fin r → ℤ) (hmu : Antitone mu)
    (hform : ∀ i, mu i = if i.val < k then 1 else 0)
    (delta : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction delta)
    (hdelta : (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r (fun i ↦ (mu i : ℂ))))
    (psi : Module.Dual ℂ (originalNativeFullCartan r))
    (hpsi : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan r mu hmu).centralCharacter psi))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr psi i).im = 0) :
    ∃ (S : Set.powersetCard (Fin r) k) (nu : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant nu ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate nu i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) psi =
        Finset.univ.val.map
          (fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate nu i).re) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) nu) := by
  obtain ⟨gamma, nu, hgamma, hdim, hocc, hdom, hquot, hnureal, hspectrum⟩ :=
    (originalZeroFinePrincipalData r).exists_quotient_real_spectrum hSRV Y mu hmu
      delta hY hlow hdelta (by
        have he : mu = centralLineWeight r k := funext hform
        rw [he]
        exact centralLineWeight_compactParameter hk) psi hpsi hreal
  have hdeltaline : (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))) := by
    simpa only [hform] using hdelta
  obtain ⟨S, ⟨e⟩⟩ := centralZero_fine_occurrence_sign_subset hk delta hdeltaline
    gamma hgamma hdim hocc
  exact ⟨S, nu, hdom, hnureal, hspectrum, hY,
    change_fine_character (originalZeroFinePrincipalData r) nu e
      (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) hquot⟩

end ClassicalFPP.SectionFour
