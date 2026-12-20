import ClassicalFPP.AdmissibleSchur
import ClassicalFPP.PairInvariantHermitianDual
import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.HermitianComparison
import ClassicalFPP.FiniteHermitianDualIso
import ClassicalFPP.FiniteCompactAverage
import ClassicalFPP.RestrictedDualFiniteSupport
import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.CompactFiniteMultiplicityTests
import ClassicalFPP.PairHeckeEquivariant

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.PairModule

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [DecidableEq ι]
  {P : AlgebraicPair B g} (X : PairModule.{u} P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

include hB hP D hD hDfin in
/-- Finite compact multiplicities give the algebraic Schur lemma for an
irreducible algebraic pair module. -/
theorem endomorphism_scalar_of_finiteMultiplicity
    (hX : X.IsIrreducible)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := X.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U X.V))
    (f : X ⟶ X) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  letI := X.coaction
  letI : Nontrivial X.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  obtain ⟨s, hs⟩ := PairHecke.exists_localUnit_pairAction D hD hDfin hP X v
  let r := CompactHecke.localUnit D hD s
  let k := PairHecke.compactInclusion D hD hDfin P hP r
  let A := PairHecke.action D hD hDfin hP X k
  let E := LinearMap.range A
  have hA : A = CompactHecke.comoduleAction X.V (r : WithConv (B →ₗ[ℂ] ℂ)) := by
    ext w
    exact PairHecke.pairAction_compact_apply D hD hDfin hP X r w
  have hEfin : FiniteDimensional ℂ E := by
    change FiniteDimensional ℂ (LinearMap.range A)
    rw [hA]
    exact CompactHecke.finite_range_compactHecke_of_finiteMultiplicity
      D hD hDfin X.coaction hB hfin r
  letI : FiniteDimensional ℂ E := hEfin
  have hfix : A v = v := by
    change PairHecke.action D hD hDfin hP X
      (PairHecke.tensorQuotient D hD hDfin P hP
        (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD s)) v = v
    exact hs s Finset.Subset.rfl
  have hEne : E ≠ ⊥ := by
    intro hz
    have hm : v ∈ E := ⟨v, hfix⟩
    rw [hz] at hm
    exact hv (by simpa using hm)
  have hstable : ∀ w ∈ E, linearMap f w ∈ E := by
    rintro w ⟨z, rfl⟩
    exact ⟨linearMap f z, (PairHecke.action_intertwines D hD hDfin hP X
      (linearMap f) (morphism_intertwines f) k z).symm⟩
  let F : Module.End ℂ E := (linearMap f).restrict hstable
  letI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEne
  obtain ⟨a, ha⟩ := F.exists_eigenvalue
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  let q := f - a • 𝟙 X
  let R := stableKernel (morphism_intertwines q)
  have hRw : w.val ∈ R.carrier := by
    change linearMap f w.val - a • w.val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val hw.apply_eq_smul)
  rcases hX.2 R.carrier R.stable with hR | hR
  · have hz : w.val = 0 := by
      simpa only [hR, TauCeti.Subcomodule.mem_bot] using hRw
    exact False.elim (hw.2 (Subtype.ext hz))
  · refine ⟨a, LinearMap.ext fun z ↦ ?_⟩
    have hz : z ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top z
    exact sub_eq_zero.mp hz

end ClassicalFPP.PairModule

namespace ClassicalFPP.PairModule.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}
  (X : PairModule.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- Algebraic Schur uniqueness gives one real normalization for all vectors of
an invariant Hermitian form. -/
theorem scalar_of_dualIso
    (H G : X.InvariantHermitianForm γ)
    (e : X ≅ restrictedHermitianDual X γ hB hP)
    (he : e.hom = H.toDualMorphism hB hP)
    (hSchur : ∀ f : X ⟶ X, ∃ a : ℂ, linearMap f = a • LinearMap.id)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  let f := G.toDualMorphism hB hP ≫ e.inv
  obtain ⟨a, ha⟩ := hSchur f
  have hforms : G.toForm = a • H.toForm := by
    ext v w
    have h := LinearMap.congr_fun ha w
    change linearMap e.inv (linearMap (G.toDualMorphism hB hP) w) = a • w at h
    have hk := congrArg (fun z : X.V ↦
      restrictedHermitianEvaluation X γ hB hP (linearMap e.hom z) v) h
    have hi := LinearMap.congr_fun (congrArg linearMap e.inv_hom_id)
      (linearMap (G.toDualMorphism hB hP) w)
    simp only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] at hi
    rw [hi, G.toDualMorphism_evaluation, map_smul, he] at hk
    simpa only [map_smul, LinearMap.smul_apply,
      H.toDualMorphism_evaluation, LinearMap.smul_apply, smul_eq_mul] using hk
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian H.toForm G.toForm
    H.hermitian G.hermitian hH hforms
  refine ⟨r, ?_, hr ▸ hforms⟩
  intro hz
  apply hG
  rw [hr, hz, Complex.ofReal_zero, zero_smul] at hforms
  exact hforms

end ClassicalFPP.PairModule.InvariantHermitianForm

namespace ClassicalFPP.PairModule.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}
  (T : PairModule.{u} P)
  (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

include hDfin h₀ in
/-- A nondegenerate invariant form on an admissible algebraic pair module
identifies the module with its rational Hermitian dual. -/
def dualIso_of_finiteMultiplicity
    (H : T.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := T.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U T.V)) :
    T ≅ restrictedHermitianDual T γ hB hP := by
  let Y := conjugateModule T γ hB
  let f := H.toDualMorphism hB hP
  have hi := formToRestrictedHermitianDual_injective T γ hB hP H.toForm
    H.lieInvariant H.compactInvariant hH
  have hsep (y : Y.V)
      (hy : ∀ x : T.V, restrictedDualEvaluation Y.coaction hB (linearMap f x) y = 0) :
      y = 0 := by
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of T.V).surjective y
    have hv := hH.1 v (fun x ↦
      (formToRestrictedHermitianDual_evaluation T γ hB hP H.toForm
        H.lieInvariant H.compactInvariant v x).symm.trans (hy x))
    rw [hv, map_zero]
  have hcut (s : Finset ι) : FiniteDimensional ℂ
      (LinearMap.range (CompactHecke.inverseCut D hD Y.coaction s)) :=
    CompactHecke.finite_range_inverseCut_of_finiteMultiplicity D hD hDfin
      Y.coaction hB i₀ h₀
      (fun _ _ _ _ c ↦ finite_hom_conjugate_of_finiteMultiplicity
        γ.coordinate hB T.coaction c hfin) s
  exact isoOfBijective f ⟨hi,
    PairHecke.surjective_restrictedDual_of_separating_finiteSupport
      D hD hDfin hP hB f hsep hcut⟩

include hB hP D hD hDfin i₀ h₀ in
/-- Two invariant Hermitian forms on an irreducible admissible algebraic pair
module differ by one nonzero real scalar. -/
theorem scalar_of_finiteMultiplicity
    (hT : T.IsIrreducible)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := T.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U T.V))
    (H G : T.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  letI : Nontrivial T.V := hT.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  exact scalar_of_dualIso T γ hB hP H G
    (dualIso_of_finiteMultiplicity T γ hB hP D hD hDfin i₀ h₀ H hH hfin) rfl
    (fun f ↦ PairModule.endomorphism_scalar_of_finiteMultiplicity
      T hB hP D hD hDfin hT hfin f) hHne hG

include hB hP in
/-- On a finite-dimensional irreducible algebraic pair module, two nonzero
invariant Hermitian forms differ by one nonzero real scalar. -/
theorem finite_scalar
    [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (H G : T.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  letI : Nontrivial T.V := hT.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  exact scalar_of_dualIso T γ hB hP H G
    (finiteInvariantHermitianDualIso T γ hB hP H hH) rfl
    (fun f ↦ T.finite_endomorphism_scalar hT f) hHne hG

end ClassicalFPP.PairModule.InvariantHermitianForm

namespace ClassicalFPP.HCModule

open PairModule

universe u

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} (X : HCModule P V)
  (γ : PairConjugation P.algebraicPair)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hP : EnvelopingCoaction.PreservesBracket P.algebraicPair.adjoint)

/-- On an irreducible admissible Harish–Chandra module, the algebraic
Hermitian-dual identification fixes the normalization of every invariant form. -/
theorem pair_forms_scalar_of_dualIso
    (hX : X.IsIrreducible)
    (H G : X.toPairModule.InvariantHermitianForm γ)
    (e : X.toPairModule ≅ restrictedHermitianDual X.toPairModule γ hB hP)
    (he : e.hom = H.toDualMorphism hB hP)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm :=
  PairModule.InvariantHermitianForm.scalar_of_dualIso X.toPairModule γ hB hP H G e he
    (fun f ↦ X.endomorphism_scalar hX hB f) hH hG

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))

include hB hP D hD hDfin i₀ h₀ in
/-- Algebraic finite multiplicities and irreducibility imply one global real
normalization for invariant pair forms on the Harish–Chandra module. -/
theorem pair_forms_scalar_of_finiteMultiplicity
    (hX : X.IsIrreducible) (H G : X.toPairModule.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  letI : Nontrivial V := hX.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  let ℓ := CompactHecke.localUnit D hD ({i₀} : Finset ι)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
      letI := c; letI := X.compactAction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U V) :=
    RationalComodule.finite_hom_of_coordinate_simple_tests X.compactAction
      X.admissible hB ℓ
      (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
      (CompactHecke.integralAtTrivial_one D hD i₀ h₀) U c
  exact X.pair_forms_scalar_of_dualIso γ hB hP hX H G
    (PairModule.InvariantHermitianForm.dualIso_of_finiteMultiplicity
      X.toPairModule γ hB hP D hD hDfin i₀ h₀ H hH hfin) rfl hHne hG

end ClassicalFPP.HCModule
