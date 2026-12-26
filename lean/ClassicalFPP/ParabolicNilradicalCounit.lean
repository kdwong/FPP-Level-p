import ClassicalFPP.NormalizedParabolicCoinvariantAdjunction
import ClassicalFPP.NilradicalCohomologyExactSequence
import ClassicalFPP.FirstQuadrantPairTotal

/-! Evaluation on the nilradical cochains of a parabolic coefficient. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B) (hB : AlgebraicPointsSeparate B)

set_option hygiene false in
local notation "C" => GKModule.{u} Q.parabolicPair
set_option hygiene false in
local notation "L" => GKModule.{u} Q.leviPair
set_option hygiene false in
local notation "A" => GKModule.{u} P.pairCoordinates
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation "j" => LieSubalgebra.inclusion Q.levi_le_parabolic
local notation "W" => Q.radicalLeviModule hB
local notation "T" n => exteriorPowerModule hB W n
local notation "adRad" => (LieAlgebra.ad ℂ Q.u).toLinearMap
local notation "ρ" X => ((X).action.comp (i)).toLinearMap
local notation "Ret" => restrictLieFunctor (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint
local notation "Y" X => (Ret).obj X

private local instance radExteriorFinite (n : ℕ) : FiniteDimensional ℂ (T n).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ Q.u).exteriorPower n)

private theorem parabolic_radicalAction_bracket (x : Q.l) (y : Q.u) :
    (i) ((W).action x y) = ⁅(j) x, (i) y⁆ := by
  apply Subtype.ext
  exact Q.radical_lie ((j) x) y

private theorem parabolic_action_bracket (X : C) (x y : Q.q) (v : X.V) :
    X.action x (X.action y v) = X.action ⁅x, y⁆ v + X.action y (X.action x v) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, sub_add_cancel]

private theorem parabolic_radical_atPoint (p : B →ₐ[ℂ] ℂ) (y : Q.u) :
    atPoint p Q.parabolicPair.adjoint ((i) y) = (i) (atPoint p Q.radicalCoaction y) :=
  atPoint_natural p (i).toLinearMap Q.parabolicRadical_adjoint y

/-- The nilradical cochain complex with a parabolic pair coefficient,
with its natural Levi pair action. -/
def parabolicNilradicalComplex (X : C) : GKModule.Cochain.{u} Q.leviPair := by
  refine cochainPairComplex hB W (Y X) (ρ X) adRad (fun y z ↦ (lie_skew z y).symm)
    ?_ (fun y z t ↦ leibniz_lie y z t) ?_ ?_ ?_ ?_
  · intro y z v
    change X.action ((i) y) (X.action ((i) z) v) =
      X.action ((i) ⁅y, z⁆) v + X.action ((i) z) (X.action ((i) y) v)
    rw [LieHom.map_lie]
    exact Q.parabolic_action_bracket X _ _ _
  · intro x y v
    change X.action ((j) x) (X.action ((i) y) v) =
      X.action ((i) ((W).action x y)) v + X.action ((i) y) (X.action ((j) x) v)
    rw [Q.parabolic_radicalAction_bracket hB]
    exact Q.parabolic_action_bracket X _ _ _
  · intro x y z
    let y' : Q.u := y
    let z' : Q.u := z
    change (W).action x ⁅y', z'⁆ =
      ⁅(W).action x y', z'⁆ + ⁅y', (W).action x z'⁆
    apply LieSubalgebra.inclusion_injective Q.radical_le_parabolic
    simp only [map_add, LieHom.map_lie, Q.parabolic_radicalAction_bracket hB]
    exact leibniz_lie _ _ _
  · intro p y v
    let v' : X.V := v
    change atPoint p X.coaction (X.action ((i) y) v') =
      X.action ((i) (atPoint p Q.radicalCoaction y)) (atPoint p X.coaction v')
    exact (X.atPoint_action p ((i) y) v').trans
      (congrArg (fun z : Q.q ↦ X.action z (atPoint p X.coaction v'))
        (Q.parabolic_radical_atPoint p y))
  · intro p y z
    let y' : Q.u := y
    let z' : Q.u := z
    change (atPoint p Q.radicalCoaction) ⁅y', z'⁆ =
      ⁅(atPoint p Q.radicalCoaction) y', (atPoint p Q.radicalCoaction) z'⁆
    apply LieSubalgebra.inclusion_injective Q.radical_le_parabolic
    rw [← Q.parabolic_radical_atPoint p ⁅y', z'⁆, LieHom.map_lie, LieHom.map_lie,
      ← Q.parabolic_radical_atPoint p y', ← Q.parabolic_radical_atPoint p z']
    exact atPoint_lie p Q.parabolicPair.adjoint Q.parabolic_preservesBracket _ _

local notation "PComplex" => Q.parabolicNilradicalComplex hB

/-- Alternating-map coordinates on the degree \(n\) parabolic nilradical term. -/
abbrev parabolicNilradicalEval (X : C) (n : ℕ) :
    ((PComplex X).term n).V ≃ₗ[ℂ] Cochain Q.u X.V n :=
  cochainPairEval hB W (Y X) n

local notation "E" => Q.parabolicNilradicalEval hB

/-- The alternating-map coordinate commutes with reindexing the exterior degree. -/
theorem parabolicNilradicalEval_reindex (X : C) {n m : ℕ} (h : n = m)
    (z : ((PComplex X).term n).V) :
    E X m (linearMap (eqToHom (congrArg (PComplex X).term h)) z) =
      (E X n z).domDomCongr (finCongr h) := by
  subst m
  simp [linearMap_id]

theorem parabolicNilradicalEval_d (X : C) (n : ℕ) (z : ((PComplex X).term n).V) :
    E X (n + 1) ((PComplex X).d n z) = differential (ρ X) adRad n (E X n z) :=
  LinearEquiv.apply_symm_apply _ _

private abbrev parabolicNilradicalTermFunctor (n : ℕ) : C ⥤ L :=
  (Ret) ⋙ tensorRight (finiteDualModule hB (T n)) hB

local notation "F" n => Q.parabolicNilradicalTermFunctor hB n

theorem parabolicNilradicalTerm_map_eval {X X' : C} (f : X ⟶ X') (n : ℕ)
    (z : ((PComplex X).term n).V) :
    E X' n (linearMap ((F n).map f) z) =
      (linearMap f).compAlternatingMap (E X n z) := by
  apply AlternatingMap.ext
  intro v
  change (exteriorPower.alternatingMapLinearEquiv.symm
    (tensorDualEval hB (T n) (Y X') (linearMap ((F n).map f) z))) v =
    linearMap f ((exteriorPower.alternatingMapLinearEquiv.symm
      (tensorDualEval hB (T n) (Y X) z)) v)
  simp only [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  exact tensorDualEval_map hB (T n) ((Ret).map f) z (exteriorPower.ιMulti ℂ n v)

/-- Functoriality of nilradical cochains in the parabolic coefficient. -/
def parabolicNilradicalComplexFunctor : C ⥤ CochainComplex L ℕ where
  obj X := (PComplex X).toCategorical
  map {X X'} f :=
    { f := fun n ↦ (F n).map f
      comm' := by
        intro n m hnm
        change n + 1 = m at hnm
        subst m
        rw [Cochain.toCategorical_d, Cochain.toCategorical_d]
        apply hom_ext
        apply LinearMap.ext
        intro z
        apply (E X' (n + 1)).injective
        change E X' (n + 1) ((PComplex X').d n (linearMap ((F n).map f) z)) =
          E X' (n + 1) (linearMap ((F (n + 1)).map f) ((PComplex X).d n z))
        rw [Q.parabolicNilradicalEval_d, Q.parabolicNilradicalTerm_map_eval,
          Q.parabolicNilradicalTerm_map_eval, Q.parabolicNilradicalEval_d]
        exact (differential_postcompose (ρ X) (ρ X') adRad
          (fun x y ↦ (lie_skew y x).symm) (linearMap f)
          (fun x v ↦ (morphism_intertwines f).1 ((i) x) v) n (E X n z)).symm }
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (F n).map_id X
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (F n).map_comp f g

local notation "Eₚ" => Q.parabolicNilradicalComplexFunctor hB

instance : (Eₚ).Additive where
  map_add := by
    intro X X' f g
    apply HomologicalComplex.hom_ext
    intro n
    exact (F n).map_add

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lie restriction to the parabolic gives the actual nilradical
cochain complex with its unchanged Levi action. -/
def nilradicalComplexRestrictionIso :
    Q.nilradicalComplexAtLeviFunctor hB ≅ Q.parabolicRestriction ⋙ (Eₚ) := by
  refine NatIso.ofComponents (fun X ↦ ?_) (fun {X X'} f ↦ ?_)
  · let J := Q.nilradicalComplexAtLevi hB X
    let K := PComplex (Q.parabolicRestriction.obj X)
    change J.toCategorical ≅ K.toCategorical
    let e (n : ℕ) : J.term n ≅ K.term n :=
      isoOfLinearEquiv (LinearEquiv.refl ℂ (J.term n).V) ⟨fun _ _ ↦ rfl, by
        change _ ∘ₗ LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id ∘ₗ _
        rw [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]⟩
    refine HomologicalComplex.Hom.isoOfComponents e ?_
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    change (e n).hom ≫ K.toCategorical.d n (n + 1) =
      J.toCategorical.d n (n + 1) ≫ (e (n + 1)).hom
    rw [Cochain.toCategorical_d, Cochain.toCategorical_d]
    exact hom_ext rfl
  · apply HomologicalComplex.hom_ext
    intro n
    exact hom_ext rfl

local notation "Res" => restrictCompactFunctor Q.compactPairRestriction
local notation "Coind" => Q.parabolicZuckermanCoinduction

/-- The parabolic coinduction counit induces a natural comparison on
the actual nilradical cochain complexes. -/
def parabolicNilradicalCounit :
    ((Coind) ⋙ (Res) ⋙ Q.nilradicalComplexAtLeviFunctor hB) ⟶ (Eₚ) :=
  (Functor.whiskerLeft (Coind) (Functor.whiskerLeft (Res)
    (Q.nilradicalComplexRestrictionIso hB).hom)) ≫
    (Functor.associator (Coind) ((Res) ⋙ Q.parabolicRestriction) (Eₚ)).inv ≫
    Functor.whiskerRight Q.parabolicZuckermanCoinductionCounit (Eₚ) ≫
    (Functor.leftUnitor (Eₚ)).hom

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On alternating maps the parabolic counit acts by postcomposition
with the counit of the composite adjunction. -/
theorem parabolicNilradicalCounit_eval (X : C) (n : ℕ)
    (z : (((Q.nilradicalComplexAtLeviFunctor hB).obj ((Res).obj ((Coind).obj X))).X n).V) :
    E X n (linearMap (((Q.parabolicNilradicalCounit hB).app X).f n) z) =
      (linearMap (Q.parabolicZuckermanCoinductionCounit.app X)).compAlternatingMap
        (Q.nilradicalCochainEval hB ((Res).obj ((Coind).obj X)) n z) := by
  let V := (Res).obj ((Coind).obj X)
  let q := Q.parabolicZuckermanCoinductionCounit.app X
  let component := ((Q.nilradicalComplexRestrictionIso hB).hom.app V).f n
  have hmap : linearMap (((Q.parabolicNilradicalCounit hB).app X).f n) z =
      linearMap ((F n).map q) (linearMap component z) := rfl
  have heval : E (Q.parabolicRestriction.obj V) n (linearMap component z) =
      Q.nilradicalCochainEval hB V n z := rfl
  exact (congrArg (E X n) hmap).trans
    ((Q.parabolicNilradicalTerm_map_eval hB q n (linearMap component z)).trans
      (congrArg (linearMap q).compAlternatingMap heval))

/-- Applying the counit to each resolving term gives the morphism of
the two double complexes. -/
def parabolicNilradicalResolvingCounit (J : CochainComplex C ℕ) :
    (((Coind) ⋙ (Res) ⋙ Q.nilradicalComplexAtLeviFunctor hB).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J ⟶
      ((Eₚ).mapHomologicalComplex (ComplexShape.up ℕ)).obj J :=
  (NatTrans.mapHomologicalComplex (Q.parabolicNilradicalCounit hB) (ComplexShape.up ℕ)).app J

/-- The functor in each exterior degree preserves exact pairs of
coefficient maps. Finite exterior powers are taken over the field
\(\mathbb C\). -/
theorem parabolicNilradicalTerm_preservesHomology (n : ℕ) :
    (F n).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply shortComplex_exact_of_range
  apply le_antisymm
    (LinearMap.range_le_ker_iff.mpr (congrArg linearMap (S.map (F n)).zero))
  intro v hv
  let g := linearMap S.g
  let f := linearMap S.f
  let R := f.range
  let i₀ := R.subtype
  let f₀ := f.rangeRestrict
  have hR : Function.Exact i₀ g := LinearMap.exact_iff.mpr (by
    rw [Submodule.range_subtype]
    exact ((shortComplex_exact_iff_range S).mp hS).symm)
  let v₂ : ((PComplex S.X₂).term n).V := v
  have hv₀ : linearMap ((F n).map S.g) v₂ = 0 := LinearMap.mem_ker.mp hv
  have hv' : g.compAlternatingMap (E S.X₂ n v₂) = 0 := by
    calc
      _ = E S.X₃ n (linearMap ((F n).map S.g) v₂) :=
        (Q.parabolicNilradicalTerm_map_eval hB S.g n v₂).symm
      _ = 0 := by rw [hv₀, map_zero]
  obtain ⟨w, hw⟩ := (cochainPostcompose_exact (N := Q.u) i₀ g Subtype.val_injective hR n
    (E S.X₂ n v₂)).mp hv'
  have hsurj : Function.Surjective f₀ := fun y ↦ by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨z, hz⟩ := cochainPostcompose_surjective f₀ hsurj n w
  refine ⟨(E S.X₁ n).symm z, (E S.X₂ n).injective ?_⟩
  have he := Q.parabolicNilradicalTerm_map_eval hB S.f n ((E S.X₁ n).symm z)
  rw [LinearEquiv.apply_symm_apply] at he
  have hf : f.compAlternatingMap z = i₀.compAlternatingMap (f₀.compAlternatingMap z) := rfl
  exact he.trans (hf.trans ((congrArg i₀.compAlternatingMap hz).trans hw))

/-- Applying any fixed exterior-degree term to an injective
resolution preserves its augmented quasi-isomorphism. -/
theorem parabolicNilradicalTerm_resolution_quasiIso {X : C}
    (I : CategoryTheory.InjectiveResolution X) (n : ℕ) :
    QuasiIso (((F n).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) := by
  letI : (F n).PreservesHomology := Q.parabolicNilradicalTerm_preservesHomology hB n
  infer_instance

local notation "s" => ComplexShape.up ℕ
local notation "BC" => HomologicalComplex₂ L (s) (s)

attribute [local instance] GKModule.hasTotal_natCochain

/-- The total nilradical complex of the compact-finite coinduced
resolving terms. -/
def parabolicNilradicalSourceTotal (J : CochainComplex C ℕ) : CochainComplex L ℕ :=
  HomologicalComplex₂.total
    ((((Coind) ⋙ (Res) ⋙ Q.nilradicalComplexAtLeviFunctor hB).mapHomologicalComplex (s)).obj J) s

/-- The total nilradical complex on the parabolic resolving terms. -/
def parabolicNilradicalTargetTotal (J : CochainComplex C ℕ) : CochainComplex L ℕ :=
  HomologicalComplex₂.total (((Eₚ).mapHomologicalComplex (s)).obj J) s

/-- The counit on the total nilradical complexes. -/
def parabolicNilradicalTotalCounit (J : CochainComplex C ℕ) :
    Q.parabolicNilradicalSourceTotal hB J ⟶ Q.parabolicNilradicalTargetTotal hB J :=
  HomologicalComplex₂.total.map (Q.parabolicNilradicalResolvingCounit hB J) s

/-- The augmented coefficient enters the total complex through the
resolving column of degree zero. -/
def parabolicNilradicalTotalAugmentation {X : C} (J : CochainComplex C ℕ)
    (a : X ⟶ J.X 0) (ha : a ≫ J.d 0 1 = 0) :
    (Eₚ).obj X ⟶ Q.parabolicNilradicalTargetTotal hB J := by
  let K : BC := ((Eₚ).mapHomologicalComplex (s)).obj J
  let b := (Eₚ).map a
  refine
    { f := fun n ↦ b.f n ≫ K.ιTotal s 0 n n (Nat.zero_add n)
      comm' := ?_ }
  intro n m hnm
  change n + 1 = m at hnm
  subst m
  change b.f n ≫ K.ιTotal s 0 n n (Nat.zero_add n) ≫
    (K.D₁ s n (n + 1) + K.D₂ s n (n + 1)) =
      ((Eₚ).obj X).d n (n + 1) ≫ b.f (n + 1) ≫
        K.ιTotal s 0 (n + 1) (n + 1) (Nat.zero_add (n + 1))
  simp only [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  rw [K.d₁_eq s (i₁' := 1) (by rfl) n (n + 1) (Nat.add_comm 1 n),
    K.d₂_eq s 0 (i₂' := n + 1) (by rfl) (n + 1) (Nat.zero_add (n + 1))]
  have h₁ : b.f n ≫ (K.d 0 1).f n = 0 := by
    change (((Eₚ).map a) ≫ (Eₚ).map (J.d 0 1)).f n = 0
    rw [← Functor.map_comp, ha, Functor.map_zero, HomologicalComplex.zero_f]
  change b.f n ≫ ((1 : ℤˣ) • _) + b.f n ≫ ((1 : ℤˣ) • _) = _
  simp only [one_smul, ← Category.assoc, h₁, zero_comp, zero_add]
  exact congrArg (fun f ↦ f ≫ K.ιTotal s 0 (n + 1) (n + 1) (Nat.zero_add (n + 1)))
    (b.comm n (n + 1))

/-- The augmentation of a parabolic injective resolution, applied
to the total nilradical complex. -/
def parabolicNilradicalResolutionAugmentation {X : C}
    (I : CategoryTheory.InjectiveResolution X) :
    (Eₚ).obj X ⟶ Q.parabolicNilradicalTargetTotal hB I.cocomplex :=
  Q.parabolicNilradicalTotalAugmentation hB I.cocomplex (I.ι.f 0) I.ι_f_zero_comp_complex_d

/-- The exact horizontal rows identify the cohomology of the
augmented coefficient with the total cohomology of its parabolic
resolving terms. The comparison is the column-zero augmentation. -/
theorem parabolicNilradicalResolutionAugmentation_quasiIso {X : C}
    (I : CategoryTheory.InjectiveResolution X) :
    QuasiIso (Q.parabolicNilradicalResolutionAugmentation hB I) := by
  let K : BC := ((Eₚ).mapHomologicalComplex (s)).obj I.cocomplex
  let a (n : ℕ) : ((Eₚ).obj X).X n ⟶ (K.X 0).X n := (F n).map (I.ι.f 0)
  letI (n : ℕ) : (F n).PreservesHomology := Q.parabolicNilradicalTerm_preservesHomology hB n
  refine total_augmentation_quasiIso K (Q.parabolicNilradicalResolutionAugmentation hB I)
    a (fun _ ↦ rfl) ?_ ?_ ?_
  · intro n
    let i₀ : X ⟶ I.cocomplex.X 0 := I.ι.f 0
    have hi := injective_of_mono i₀
    intro v w hvw
    apply (E X n).injective
    apply cochainPostcompose_injective (linearMap i₀) hi n
    exact (Q.parabolicNilradicalTerm_map_eval hB i₀ n v).symm.trans
      ((congrArg (E (I.cocomplex.X 0) n) hvw).trans
        (Q.parabolicNilradicalTerm_map_eval hB i₀ n w))
  · intro q
    exact LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range _).mp (I.exact₀.map (F q))).symm
  · intro p q
    exact LinearMap.exact_iff.mpr
      ((shortComplex_exact_iff_range _).mp ((I.exact_succ p).map (F q))).symm

/-- The total counit on a specified bidegree is the cochain map given
by termwise evaluation in the corresponding resolving degree. -/
theorem parabolicNilradicalTotalCounit_on_summand
    (J : CochainComplex C ℕ) (p q : ℕ) :
    let K : BC := (((Coind) ⋙ (Res) ⋙ Q.nilradicalComplexAtLeviFunctor hB).mapHomologicalComplex (s)).obj J
    let M : BC := ((Eₚ).mapHomologicalComplex (s)).obj J
    K.ιTotal s p q (p + q) rfl ≫ (Q.parabolicNilradicalTotalCounit hB J).f (p + q) =
      ((Q.parabolicNilradicalCounit hB).app (J.X p)).f q ≫
        M.ιTotal s p q (p + q) rfl := by
  exact HomologicalComplex₂.ιTotal_map _ _ _ _ p q (p + q) rfl

end ClassicalFPP.ProperThetaStableParabolic
