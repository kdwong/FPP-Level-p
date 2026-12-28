import ClassicalFPP.InducedEnvelopingCochainComplexIso
import ClassicalFPP.InducedEnvelopingCochainAction
import ClassicalFPP.NilradicalHigherCentralAction
import ClassicalFPP.PairCochainEnvelopingAction

noncomputable section

open CategoryTheory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g l V : Type u} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A l} [P.Presentation]
  (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g) (β : l →ₗ⁅ℂ⁆ Module.End ℂ N)
  [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
  (J : Representations.Cochain.{u} P)
  (e : ∀ n, (J.term n).V ≃ₗ[ℂ] Cochain N V n)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "X" => ModuleCat.of (U g) V
local notation "K" => inducedEnvelopingChains N
local notation "I" => (inducedEnvelopingComplex N).linearYonedaObj ℂ X
local notation "E" => inducedEnvelopingCochainEval (V := V) N
local notation "br" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "ρ" => inducedEnvelopingCoefficientAction (V := V) N

omit [FiniteDimensional ℂ g] in
private theorem normalizerPostcomp_scalar (z : Subalgebra.center ℂ (U g)) (c : ℂ)
    (hz : ∀ v : V, z.val • v = c • v) (n : ℕ) :
    HomologicalComplex.homologyMap
      (linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex N) (centralModuleEnd z X)) n =
      c • 𝟙 ((I).homology n) := by
  have ha : linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex N) (centralModuleEnd z X) =
      c • 𝟙 (I) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    change F ≫ centralModuleEnd z X = c • F
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change z.val • F.hom v = (algebraMap ℂ (U g) c) • F.hom v
    rw [IsScalarTower.algebraMap_smul]
    exact hz (F.hom v)
  rw [ha]
  change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).map
        (c • 𝟙 (I))) = _
  rw [show (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).map
      (c • 𝟙 (I)) = c • 𝟙 ((I).sc n) by rfl,
    ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

private abbrev evaluatedCochain (n : ℕ) : (K n →ₗ[U g] V) ≃ₗ[ℂ] (J.term n).V :=
  (E n).trans (e n).symm

local notation "T" => evaluatedCochain N J e
local notation "Lift" => inducedEnvelopingNormalizerLift N j β

set_option maxHeartbeats 1200000 in
private theorem evaluatedCochain_enveloping
    (he : ∀ n (x : l) (v : (J.term n).V), e n ((J.term n).action x v) =
      cochainAction (Algebra.lsmul ℂ ℂ V (ι (j x))) (β x) n (e n v))
    (n : ℕ) (a : U l) (F : K n →ₗ[U g] V) :
    T n (F.comp (Lift n (envelopingAntipode a))) =
      (UniversalEnvelopingAlgebra.lift ℂ (J.term n).action) a (T n F) := by
  let L := Lift n
  let σ := UniversalEnvelopingAlgebra.lift ℂ (J.term n).action
  change T n (F.comp (L (envelopingAntipode a))) = σ a (T n F)
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing F with
  | «ι» x =>
    have hL : L (ι x) = inducedEnvelopingNormalizerAction N j β n x :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
    have hσ : σ (ι x) = (J.term n).action x :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
    rw [envelopingAntipode_ι, map_neg L, hL, LinearMap.comp_neg, hσ]
    apply (e n).injective
    rw [he]
    have hT (G : K n →ₗ[U g] V) : e n (T n G) = E n G :=
      (e n).apply_symm_apply (E n G)
    simp only [hT, inducedEnvelopingCochainEval_comp_normalizer_neg]
  | algebraMap c =>
    have hF : F.comp (L (algebraMap ℂ (U l) c)) = c • F := by
      rw [L.commutes, Algebra.algebraMap_eq_smul_one]
      apply LinearMap.ext
      intro v
      change F (c • v) = c • F v
      exact (F.restrictScalars ℂ).map_smul c v
    rw [envelopingAntipode_algebraMap, hF, (T n).map_smul, σ.commutes]
    rfl
  | add a b ha hb =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    rw [envelopingAntipode_mul, map_mul L, map_mul σ]
    change T n ((F.comp (L (envelopingAntipode b))).comp (L (envelopingAntipode a))) = _
    rw [ha, hb]
    exact (Module.End.mul_apply (σ a) (σ b) (T n F)).symm

set_option maxHeartbeats 1400000 in
/-- The projected central action on the cohomology of a pair realization
of the cochains equals the scalar action on the original coefficient. -/
theorem pairCohomology_normalizer_eq_scalar
    (hβ : ∀ (x : l) (y : N), (β x y : g) = ⁅j x, (y : g)⁆)
    (hd : ∀ n (v : (J.term n).V), e (n + 1) (J.d n v) = differential ρ br n (e n v))
    (he : ∀ n (x : l) (v : (J.term n).V), e n ((J.term n).action x v) =
      cochainAction (Algebra.lsmul ℂ ℂ V (ι (j x))) (β x) n (e n v))
    (z : Subalgebra.center ℂ (U g)) (a : U l)
    (ha : z.val - TauCeti.UniversalEnvelopingAlgebra.map ℂ j a ∈
      Submodule.span ℂ {v : U g | ∃ (x : N) (w : U g), v = w * ι (x : g)})
    (c : ℂ) (hz : ∀ v : V, z.val • v = c • v) (n : ℕ) (v : (J.cohomology n).V) :
    (UniversalEnvelopingAlgebra.lift ℂ (J.cohomology n).action) a v = c • v := by
  let iso := inducedEnvelopingCochainComplexIso N J.underlyingComplex e (by
    intro i v
    have hdi : (J.underlyingComplex.d i (i + 1)).hom = J.d i := by
      change (Representations.forgetLinear.map (J.toCategorical.d i (i + 1))).hom = J.d i
      rw [Representations.Cochain.toCategorical_d]
      rfl
    change e (i + 1) ((J.underlyingComplex.d i (i + 1)).hom v) = _
    rw [hdi]
    exact hd i v)
  let chain := inducedNormalizerChainEnd N j β hβ (envelopingAntipode a)
  have hc : linearYonedaObjPrecomp (R := ℂ) chain X ≫ iso.hom =
      iso.hom ≫ J.underlyingEnvelopingEnd a := by
    apply HomologicalComplex.Hom.ext
    funext m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    change T m (F.hom.comp (Lift m (envelopingAntipode a))) =
      (UniversalEnvelopingAlgebra.lift ℂ (J.term m).action) a (T m F.hom)
    exact evaluatedCochain_enveloping N j β J e he m a F.hom
  have hh := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hc
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    show HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := ℂ) chain X) n =
      HomologicalComplex.homologyMap
        (linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex N) (centralModuleEnd z X)) n from
      inducedNormalizer_homologyMap_eq_central N j β hβ z a ha X n,
    normalizerPostcomp_scalar N z c hz n] at hh
  apply J.cohomology_enveloping_eq_smul_of_homologyMap a n c _ v
  apply (cancel_epi (HomologicalComplex.homologyMapIso iso n).hom).mp
  change HomologicalComplex.homologyMap iso.hom n ≫
      HomologicalComplex.homologyMap (J.underlyingEnvelopingEnd a) n =
    HomologicalComplex.homologyMap iso.hom n ≫ (c • 𝟙 _)
  rw [Linear.comp_smul, Category.comp_id]
  rw [Linear.smul_comp, Category.id_comp] at hh
  exact hh.symm

end ClassicalFPP.LieCochain
