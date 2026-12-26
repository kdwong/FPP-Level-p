import ClassicalFPP.RightInductionCompactCounitRestriction
import ClassicalFPP.RightInductionCompactResolvingComparison
import ClassicalFPP.RelativePairCoefficientCochainMap
import ClassicalFPP.ParabolicTopTransverseExtension
import ClassicalFPP.RelativeAugmentationEvaluation
import ClassicalFPP.RightInductionTopTransverseLift

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["resolvingRelativeCounitOnCompactRadical_normalized",
    "resolvingRelativeHomToParabolicCochain_eval",
    "resolvingRelativeHomToParabolicCochain_injective_endpoint",
    "resolvingRelativeHomToParabolicCochain_d",
    "resolvingRelativeHomToParabolicCochain_d_cast",
    "resolvingRelativeHomToParabolicCochain_map"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CochainComplex.HomComplex LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.GKModule ClassicalFPP.LieCochain
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "S" => Q.degree
local notation "N" => P.k.comap Q.u.incl
local notation "r" => Q.compactRadicalCompactIncl
local notation "bN" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "bK" => (LieAlgebra.ad ℂ P.k).toLinearMap
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "Coind" => Q.lieCoinductionFunctor
local notation:max "X" W:arg => (Coind).obj W
local notation:max "Y" W:arg => (ResM).obj (X W)
set_option hygiene false in
local notation "PMod" => GKModule.{u} Q.parabolicPair
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB
local notation:max "GW" T:arg W:arg => (G T).obj (Y W)
local notation:max "Rel" T:arg W:arg => relativePairCochains (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GW T W)
local notation:max "d" T:arg W:arg => relativePairCochainDifferential (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GW T W) (Q.compactLeviTangentPair_full hC hB)
set_option hygiene false in
local notation:max "ε" W:arg => RationalCoinduction.evaluation.{u, u, u} Q.q W Q.ambient_preservesBracket
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation:max "ρ" W:arg => ((W).action.comp ((i).comp (N).incl)).toLinearMap

attribute [local instance] ClassicalFPP.GKModule.finiteDimensional_restrictCompact

variable (T : GKModule.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

/-- Evaluate the tensor coefficient at a compact vector and the coinduced
coefficient at the unit of the enveloping algebra. -/
def resolvingCompactCoefficientEvaluation (W : PMod) (v : T.V) :
    (GW T W).V →ₗ[ℂ] W.V :=
  (ε W).comp ((LinearMap.applyₗ (R := ℂ) (M₂ := (Y W).V) v).comp
    (tensorDualEval hB (T₀ T) (Y W)).toLinearMap)

local notation:max "e" W:arg v:arg => C.resolvingCompactCoefficientEvaluation T W v

private theorem resolvingCompactCoefficientEvaluation_action (W : PMod)
    (v : T.V) (hv : ∀ x : N, T.action (r x) v = 0)
    (x : N) (y : (GW T W).V) :
    e W v ((GW T W).action (r x) y) = (ρ W) x (e W v y) := by
  change (ε W) (tensorDualEval hB (T₀ T) (Y W) ((GW T W).action (r x) y) v) = _
  have ht := tensorDualEval_action hB (T₀ T) (Y W) (r x) y v
  have hx : (T₀ T).action (r x) v = 0 := hv x
  rw [hx, map_zero, sub_zero] at ht
  refine (congrArg (ε W) ht).trans ?_
  have hε := (RationalCoinduction.evaluation_isCounit.{u, u, u}
    Q.q W Q.ambient_preservesBracket).1.1
  exact hε ((i) (x : Q.u)) (tensorDualEval hB (T₀ T) (Y W) y v)

/-- Restriction of relative cochains to the compact positive nilradical,
followed by evaluation in the parabolic coefficient. -/
def resolvingRelativeCounitOnCompactRadical (W : PMod) (v : T.V) (n : ℕ) :
    Rel T W n →ₗ[ℂ] Cochain N W.V n where
  toFun f := (e W v).compAlternatingMap (f.val.compLinearMap (r).toLinearMap)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp

local notation:max "E" W:arg v:arg => C.resolvingRelativeCounitOnCompactRadical T W v

/-- Restriction and evaluation commute with the Lie algebra differential. -/
theorem resolvingRelativeCounitOnCompactRadical_d (W : PMod) (v : T.V)
    (hv : ∀ x : N, T.action (r x) v = 0) (n : ℕ) (f : Rel T W n) :
    E W v (n + 1) (d T W n f) = differential (ρ W) bN n (E W v n f) := by
  change (e W v).compAlternatingMap
    ((differential (GW T W).action.toLinearMap bK n f.val).compLinearMap (r).toLinearMap) = _
  exact differential_natural (ρ W) bN (GW T W).action.toLinearMap bK
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    (r).toLinearMap (e W v) (fun x y ↦ (r).map_lie x y)
    (C.resolvingCompactCoefficientEvaluation_action T W v hv) f.val

private theorem resolvingTensorDualEval_map {Y₁ Y₂ : GKModule.{u} M} (a : Y₁ ⟶ Y₂)
    (z : ((G T).obj Y₁).V) (v : T.V) :
    tensorDualEval hB (T₀ T) Y₂ (linearMap ((G T).map a) z) v =
      linearMap a (tensorDualEval hB (T₀ T) Y₁ z v) := by
  exact tensorDualEval_map hB (T₀ T) a z v

/-- Restriction and evaluation commute with morphisms of parabolic coefficients. -/
theorem resolvingRelativeCounitOnCompactRadical_map {W W' : PMod} (f : W ⟶ W')
    (v : T.V) (n : ℕ) (z : Rel T W n) :
    E W' v n (relativePairCoefficientMap (H) (M) (L)
      (hP) (hi) hB (hinc) (hder) (Q.compactLeviTangentPair_full hC hB)
      ((G T).map ((ResM).map ((Coind).map f))) n z) =
    (linearMap f).compAlternatingMap (E W v n z) := by
  apply AlternatingMap.ext
  intro x
  let a := (ResM).map ((Coind).map f)
  change (ε W') (tensorDualEval hB (T₀ T) (Y W')
    ((relativePairCoefficientMap (H) (M) (L) (hP) (hi) hB (hinc) (hder)
      (Q.compactLeviTangentPair_full hC hB) ((G T).map a) n z).val (fun j ↦ r (x j))) v) = _
  have hm := relativePairCoefficientMap_apply (H) (M) (L) (hP) (hi) hB (hinc) (hder)
    (Q.compactLeviTangentPair_full hC hB) ((G T).map a) n z (fun j ↦ r (x j))
  have ht := C.resolvingTensorDualEval_map T a (z.val (fun j ↦ r (x j))) v
  refine (congrArg (ε W') ((congrArg
    (fun u : (GW T W').V ↦ tensorDualEval hB (T₀ T) (Y W') u v) hm).trans ht)).trans ?_
  exact LinearMap.congr_fun
    (RationalCoinduction.lieCoinduction_map_counit Q.q Q.ambientPair Q.parabolicPair
      Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion f) _

/-- For a normalized nilradical-trivial coefficient the resolving evaluation
is the original normalized compact counit. -/
theorem resolvingRelativeCounitOnCompactRadical_normalized
    (Z : GKModule.{u} Q.leviPair) (v : T.V) (n : ℕ)
    (f : Rel T (Q.normalizedParabolic Z) n) :
    E (Q.normalizedParabolic Z) v n f =
      C.normalizedRelativeCounitOnCompactRadical T Z v n f := rfl

local notation "hQ" => Q.compactLeviTangentPair_full hC hB
local notation "hred" => C.levi_isLinearlyReductive
local notation "R" => Q.noncompactRadicalDegree
local notation "Ldet" => ⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule)
/-- The relative projective resolution tensored with the restricted compact type. -/
abbrev compactTypeProjectiveResolution : CategoryTheory.ProjectiveResolution (T₀ T) :=
  relativePairProjectiveResolutionTensor (H) (M) (L)
    (hP) (hi) hB (hinc) (hder) (hQ) (hred) (T₀ T)

local notation "J" => C.compactTypeProjectiveResolution T
local notation:max "κ" W:arg => relativePairTensorCochainIso (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (hQ) (hred) (T₀ T) (Y W)
local notation:max "A" W:arg => ((Q.parabolicNilradicalComplexFunctor hB).obj W)
local notation:max "Pᵥ" W:arg n:arg => Q.parabolicNilradicalEval hB W (n + R)

/-- In exterior degree zero, precomposition with the relative augmentation
gives ordinary evaluation of the injective counit at the chosen vector. -/
theorem resolvingRelativeCounitOnCompactRadical_augmentation
    (W : PMod) (v : T.V) (a : T₀ T ⟶ Y W) (x : Fin 0 → N) :
    E W v 0 ((κ W).hom.f 0 ((J).π.f 0 ≫ a)) x =
      (ε W) (linearMap a v) := by
  change (ε W) (tensorDualEval hB (T₀ T) (Y W)
    (((κ W).hom.f 0 ((J).π.f 0 ≫ a)).val (fun k ↦ r (x k))) v) = _
  have ht := relativePairTensorCochainIso_hom_eval (H) (M) (L) (hP) (hi) hB (hinc) (hder)
    (hQ) (hred) (T₀ T) (Y W) 0 ((J).π.f 0 ≫ a) (fun j ↦ r (x j)) v
  refine (congrArg (ε W) ht).trans ?_
  let k := compactLieInducedGenerator (H)
    (relativeExteriorGKModule (H) (M) (L) (hP) (hi) hB (hinc) (hder) 0).action
    (exteriorPower.ιMulti ℂ 0 (fun j ↦ (H).toSubmodule.mkQ (r (x j))))
  change (ε W) (linearMap a (linearMap ((J).π.f 0) (k ⊗ₜ[ℂ] v))) = _
  have hπ : linearMap ((J).π.f 0) (k ⊗ₜ[ℂ] v) =
      (linearMap (relativePairAugmentation (H) (M) (L) (hP) (hi) hB (hinc) (hder)) k).down • v := rfl
  have ha : (linearMap (relativePairAugmentation (H) (M) (L)
      (hP) (hi) hB (hinc) (hder)) k).down = (1 : ℂ) :=
    congrArg ULift.down (relativePairAugmentation_generator_zero (H) (M) (L)
      (hP) (hi) hB (hinc) (hder) (fun j ↦ r (x j)))
  rw [hπ, ha]
  exact congrArg ((ε W) ∘ linearMap a) (one_smul ℂ v)

/-- Postcomposition with the compact resolving augmentation takes the
relative representative to its termwise parabolic augmentation. -/
theorem resolvingRelativeCounitOnCompactRadical_postaugment
    (Z : GKModule.{u} Q.leviPair) {W : PMod}
    (f : Q.normalizedParabolic Z ⟶ W) (v : T.V) (n : ℕ) (z : (J).complex.X n ⟶ Y (Q.normalizedParabolic Z)) :
    E W v n ((κ W).hom.f n (z ≫ (ResM).map ((Coind).map f))) =
      (linearMap f).compAlternatingMap
        (C.normalizedRelativeCounitOnCompactRadical T Z v n
          ((κ (Q.normalizedParabolic Z)).hom.f n z)) := by
  let b := (ResM).map ((Coind).map f)
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.congr_hom
      (relativePairTensorCochainIso_naturality (H) (M) (L)
        (hP) (hi) hB (hinc) (hder) (hQ) (hred) (T₀ T) b) n)) z
  change (κ W).hom.f n (z ≫ b) =
    relativePairCoefficientMap (H) (M) (L) (hP) (hi) hB (hinc) (hder)
      (hQ) ((G T).map b) n ((κ (Q.normalizedParabolic Z)).hom.f n z) at hc
  exact (congrArg (E W v n) hc).trans
    (C.resolvingRelativeCounitOnCompactRadical_map T f v n ((κ (Q.normalizedParabolic Z)).hom.f n z))

/-- The image of a term in the relative projective resolution under evaluation
on the compact highest vector and the transverse volume form. -/
def resolvingRelativeHomToParabolicCochain (W : PMod) (v : T.V)
    (φ : Module.Dual ℂ Ldet) (a : ℕ) :
    ((J).complex.X a ⟶ Y W) →ₗ[ℂ] (((A W).X (a + R)).V) :=
  (Pᵥ W a).symm.toLinearMap.comp
    ((Q.parabolicTopTransverseExtension a).comp
      ((Q.parabolicTopTransverseVolumeMap W φ a).comp
        ((E W v a).comp ((κ W).hom.f a).hom)))

local notation:max "EJ" W:arg v:arg φ:arg a:arg => C.resolvingRelativeHomToParabolicCochain T W v φ a

private theorem resolvingRelativeHomToParabolicCochain_eval
    (W : PMod) (v : T.V) (φ : Module.Dual ℂ Ldet) (a : ℕ) (z : (J).complex.X a ⟶ Y W) :
    Pᵥ W a (EJ W v φ a z) = Q.parabolicTopTransverseExtension a
      (Q.parabolicTopTransverseVolumeMap W φ a (E W v a ((κ W).hom.f a z))) :=
  (Pᵥ W a).apply_symm_apply _

/-- Evaluation of the top transverse source vector is the exterior-degree-zero
image of the injective representative. -/
theorem resolvingRelativeHomToParabolicCochain_injective_endpoint
    (W : PMod) (v : T.V) (φ : Module.Dual ℂ Ldet)
    (a : T₀ T ⟶ Y W) (y : ((Q.parabolicZuckermanCoinduction).obj W).V)
    (hy : (ε W) (linearMap a v) = linearMap (Q.parabolicZuckermanCoinductionCounit.app W) y) :
    linearMap (((Q.parabolicNilradicalCounit hB).app W).f (0 + R))
      (C.topTransverseVector ((restrictCompactFunctor Q.compactPairRestriction).obj
        ((Q.parabolicZuckermanCoinduction).obj W)) φ y) =
      EJ W v φ 0 ((J).π.f 0 ≫ a) := by
  apply (Pᵥ W 0).injective
  refine (Q.parabolicNilradicalCounit_eval hB W (0 + R)
    (C.topTransverseVector ((restrictCompactFunctor Q.compactPairRestriction).obj
      ((Q.parabolicZuckermanCoinduction).obj W)) φ y)).trans ?_
  refine Eq.trans ?_ (C.resolvingRelativeHomToParabolicCochain_eval T W v φ 0 ((J).π.f 0 ≫ a)).symm
  change (linearMap (Q.parabolicZuckermanCoinductionCounit.app W)).compAlternatingMap
      (Q.extendTransverseCochain hB
        ((restrictCompactFunctor Q.compactPairRestriction).obj
          ((Q.parabolicZuckermanCoinduction).obj W)) 0
        ((AlternatingMap.constLinearEquivOfIsEmpty).toLinearMap (φ.smulRight y))) = _
  rw [← Q.parabolicTopTransverseExtension_agrees_ambient]
  refine (Q.parabolicTopTransverseExtension_postcompose
    (linearMap (Q.parabolicZuckermanCoinductionCounit.app W)) 0
    (AlternatingMap.constLinearEquivOfIsEmpty (φ.smulRight y))).trans ?_
  apply congrArg (Q.parabolicTopTransverseExtension 0)
  apply AlternatingMap.ext
  intro x
  apply LinearMap.ext
  intro t
  change linearMap (Q.parabolicZuckermanCoinductionCounit.app W) (φ t • y) =
    φ t • E W v 0 ((κ W).hom.f 0 ((J).π.f 0 ≫ a)) x
  have he := C.resolvingRelativeCounitOnCompactRadical_augmentation T W v a x
  exact (map_smul (linearMap (Q.parabolicZuckermanCoinductionCounit.app W)) (φ t) y).trans
    (congrArg (fun w : W.V ↦ φ t • w) (he.trans hy).symm)

set_option maxHeartbeats 1800000 in
/-- The vertical differential is precomposition with the differential of
the projective resolution. -/
theorem resolvingRelativeHomToParabolicCochain_d
    (W : PMod) (v : T.V) (hv : ∀ x : N, T.action (r x) v = 0)
    (φ : Module.Dual ℂ Ldet) (a : ℕ) (z : (J).complex.X a ⟶ Y W) :
    (Q.parabolicNilradicalEval hB W (a + R + 1)
      (linearMap ((A W).d (a + R) (a + R + 1)) (EJ W v φ a z))).domDomCongr
      (finCongr (Nat.add_right_comm a 1 R).symm) =
    Pᵥ W (a + 1) (EJ W v φ (a + 1) ((J).complex.d (a + 1) a ≫ z)) := by
  have hd : (relativePairCochainComplex (H) (M) (L) (hP) (hi) hB (hinc) (hder)
      (GW T W) (hQ)).d a (a + 1) = ModuleCat.ofHom (d T W a) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of ℂ (Rel T W n)) (fun n ↦ ModuleCat.ofHom (d T W n)) a
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((κ W).hom.comm a (a + 1)).symm) z
  rw [ChainComplex.linearYonedaObj_d, hd] at hc
  change (κ W).hom.f (a + 1) ((J).complex.d (a + 1) a ≫ z) =
    d T W a ((κ W).hom.f a z) at hc
  refine Eq.trans ?_ (C.resolvingRelativeHomToParabolicCochain_eval T W v φ
    (a + 1) ((J).complex.d (a + 1) a ≫ z)).symm
  erw [GKModule.Cochain.toCategorical_d]
  have hdE := (Q.parabolicNilradicalEval_d hB W (a + R) (EJ W v φ a z)).trans
    (congrArg (differential (W.action.comp (i)).toLinearMap
      (LieAlgebra.ad ℂ Q.u).toLinearMap (a + R))
      (C.resolvingRelativeHomToParabolicCochain_eval T W v φ a z))
  refine (congrArg (fun g : Cochain Q.u W.V (a + R + 1) ↦
    g.domDomCongr (finCongr (Nat.add_right_comm a 1 R).symm)) hdE).trans ?_
  refine (Q.parabolicTopTransverseExtension_d W a
    (Q.parabolicTopTransverseVolumeMap W φ a (E W v a ((κ W).hom.f a z)))).trans ?_
  apply congrArg (Q.parabolicTopTransverseExtension (a + 1))
  refine (Q.parabolicTopTransverseVolumeMap_d W φ a (E W v a ((κ W).hom.f a z))).symm.trans ?_
  exact congrArg (Q.parabolicTopTransverseVolumeMap W φ (a + 1))
    ((C.resolvingRelativeCounitOnCompactRadical_d T W v hv a ((κ W).hom.f a z)).symm.trans
      (congrArg (E W v (a + 1)) hc.symm))

/-- The vertical equality in the parabolic coefficient terms, with the
exterior-degree reindexing made explicit. -/
theorem resolvingRelativeHomToParabolicCochain_d_cast
    (W : PMod) (v : T.V) (hv : ∀ x : N, T.action (r x) v = 0)
    (φ : Module.Dual ℂ Ldet) (a : ℕ) (z : (J).complex.X a ⟶ Y W) :
    linearMap (eqToHom (congrArg (A W).X (Nat.add_right_comm a 1 R).symm))
      (linearMap ((A W).d (a + R) (a + R + 1)) (EJ W v φ a z)) =
      EJ W v φ (a + 1) ((J).complex.d (a + 1) a ≫ z) := by
  apply (Pᵥ W (a + 1)).injective
  refine (Q.parabolicNilradicalEval_reindex hB W (Nat.add_right_comm a 1 R).symm
    (linearMap ((A W).d (a + R) (a + R + 1)) (EJ W v φ a z))).trans ?_
  exact C.resolvingRelativeHomToParabolicCochain_d T W v hv φ a z

/-- The horizontal differential is postcomposition with the resolving
coefficient differential. -/
theorem resolvingRelativeHomToParabolicCochain_map {W W' : PMod}
    (f : W ⟶ W') (v : T.V) (φ : Module.Dual ℂ Ldet) (a : ℕ)
    (z : (J).complex.X a ⟶ Y W) :
    linearMap (((Q.parabolicNilradicalComplexFunctor hB).map f).f (a + R))
        (EJ W v φ a z) =
      EJ W' v φ a (z ≫ (ResM).map ((Coind).map f)) := by
  let b := (ResM).map ((Coind).map f)
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.congr_hom
      (relativePairTensorCochainIso_naturality (H) (M) (L)
        (hP) (hi) hB (hinc) (hder) (hQ) (hred) (T₀ T) b) a)) z
  change (κ W').hom.f a (z ≫ b) =
    relativePairCoefficientMap (H) (M) (L) (hP) (hi) hB (hinc) (hder)
      (hQ) ((G T).map b) a ((κ W).hom.f a z) at hc
  apply (Pᵥ W' a).injective
  refine (Q.parabolicNilradicalTerm_map_eval hB f (a + R) (EJ W v φ a z)).trans ?_
  refine Eq.trans ?_ (C.resolvingRelativeHomToParabolicCochain_eval T W' v φ a (z ≫ b)).symm
  refine (congrArg (linearMap f).compAlternatingMap
    (C.resolvingRelativeHomToParabolicCochain_eval T W v φ a z)).trans ?_
  refine (Q.parabolicTopTransverseExtension_postcompose (linearMap f) a
    (Q.parabolicTopTransverseVolumeMap W φ a (E W v a ((κ W).hom.f a z)))).trans ?_
  apply congrArg (Q.parabolicTopTransverseExtension a)
  have hmap := (congrArg (E W' v a) hc).trans
    (C.resolvingRelativeCounitOnCompactRadical_map T f v a ((κ W).hom.f a z))
  refine Eq.trans ?_ (congrArg (Q.parabolicTopTransverseVolumeMap W' φ a) hmap).symm
  apply AlternatingMap.ext
  intro x
  apply LinearMap.ext
  intro t
  change linearMap f (φ t • _) = φ t • linearMap f _
  rw [map_smul]

end ClassicalFPP.BottomLayerCartan
