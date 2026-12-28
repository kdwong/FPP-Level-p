import ClassicalFPP.TensorRestrictionTriangle
import ClassicalFPP.NormalizedParabolicCoinvariantAdjunction
import ClassicalFPP.NilradicalCohomologyExactSequence
import ClassicalFPP.FirstQuadrantPairTotal

/-! Evaluation on the nilradical cochains of a parabolic coefficient. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The restriction isomorphism acts as the identity on the underlying
tensor space. -/
private theorem restrictionTriangle_apply {B₀ g h k : Type u}
    [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing k] [LieAlgebra ℂ k]
    {S : GKCoordinates B₀ g} [S.Presentation] {M : GKCoordinates B₀ h} [M.Presentation]
    {U : GKCoordinates B₀ k} [U.Presentation]
    (a : k →ₗ⁅ℂ⁆ g) (ia : a.comp U.inclusion = S.inclusion)
    (ha : (a.toLinearMap.rTensor B₀).comp U.adjoint.coact = S.adjoint.coact.comp a.toLinearMap)
    (b : k →ₗ⁅ℂ⁆ h) (ib : b.comp U.inclusion = M.inclusion)
    (hb : (b.toLinearMap.rTensor B₀).comp U.adjoint.coact = M.adjoint.coact.comp b.toLinearMap)
    (c : h →ₗ⁅ℂ⁆ g) (ic : c.comp M.inclusion = S.inclusion)
    (hc : (c.toLinearMap.rTensor B₀).comp M.adjoint.coact = S.adjoint.coact.comp c.toLinearMap)
    (abc : ∀ x, a x = c (b x)) (h₀ : AlgebraicPointsSeparate B₀)
    (X : Representations.{u} S) (D : Representations.{u} U)
    (z : X.V ⊗[ℂ] D.V) :
    linearMap (tensorRestrictionTriangle (S := S) (M := M) (U := U)
      a ia ha b ib hb c ic hc abc h₀ X D).hom z = z := rfl

section

variable {B₀ l₀ : Type u} [CommRing B₀] [HopfAlgebra ℂ B₀]
  [LieRing l₀] [LieAlgebra ℂ l₀] {R : GKCoordinates B₀ l₀} [R.Presentation]
  (h₀ : AlgebraicPointsSeparate B₀) (D : Representations.{u} R) [FiniteDimensional ℂ D.V]

private local instance cochainValueFinite (n : ℕ) :
    FiniteDimensional ℂ (exteriorPowerModule h₀ D n).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ D.V).exteriorPower n)

/-- Evaluation of the tensor representing a cochain uses only the vector
space of the coefficient module. -/
private def cochainValue (n : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U]
    (z : U ⊗[ℂ] Module.Dual ℂ (exteriorPowerModule h₀ D n).V) :
    LieCochain.Cochain D.V U n :=
  exteriorPower.alternatingMapLinearEquiv.symm
    (dualTensorHomEquiv ℂ (exteriorPowerModule h₀ D n).V U
      (TensorProduct.comm ℂ U (Module.Dual ℂ (exteriorPowerModule h₀ D n).V) z))

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions

set_option maxHeartbeats 240000 in
/-- Evaluation on alternating cochains commutes with restriction through
an intermediate algebra. Both routes use the original coefficient space. -/
private theorem restrictionTriangle_cochains {B₀ g h k : Type u}
    [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing k] [LieAlgebra ℂ k]
    {S : GKCoordinates B₀ g} [S.Presentation] {M : GKCoordinates B₀ h} [M.Presentation]
    {U : GKCoordinates B₀ k} [U.Presentation]
    (a : k →ₗ⁅ℂ⁆ g) (ia : a.comp U.inclusion = S.inclusion)
    (ha : (a.toLinearMap.rTensor B₀).comp U.adjoint.coact = S.adjoint.coact.comp a.toLinearMap)
    (b : k →ₗ⁅ℂ⁆ h) (ib : b.comp U.inclusion = M.inclusion)
    (hb : (b.toLinearMap.rTensor B₀).comp U.adjoint.coact = M.adjoint.coact.comp b.toLinearMap)
    (c : h →ₗ⁅ℂ⁆ g) (ic : c.comp M.inclusion = S.inclusion)
    (hc : (c.toLinearMap.rTensor B₀).comp M.adjoint.coact = S.adjoint.coact.comp c.toLinearMap)
    (abc : ∀ x, a x = c (b x)) (h₀ : AlgebraicPointsSeparate B₀)
    (X : Representations.{u} S) (D : Representations.{u} U)
    [FiniteDimensional ℂ D.V] (n : ℕ)
    (z : (cochainPairTerm h₀ D ((restrictLieFunctor a ia ha).obj X) n).V) :
    cochainPairEval h₀ D
      ((restrictLieFunctor b ib hb).obj ((restrictLieFunctor c ic hc).obj X)) n
      (linearMap (tensorRestrictionTriangle (S := S) (M := M) (U := U)
        a ia ha b ib hb c ic hc abc h₀ X (finiteDualModule h₀ (exteriorPowerModule h₀ D n))).hom z) =
    cochainPairEval h₀ D ((restrictLieFunctor a ia ha).obj X) n z :=
  congrArg (cochainValue h₀ D n X.V)
    (restrictionTriangle_apply (S := S) (M := M) (U := U) a ia ha b ib hb c ic hc abc h₀ X
      (finiteDualModule h₀ (exteriorPowerModule h₀ D n)) z)

end

/-- An isomorphism of the terms of two cochain complexes commutes with the
differentials if both complexes are evaluated in the same spaces, with the
same differential, and evaluation on the second complex is injective. -/
private def cochainIsoOfEvaluation {B₀ l₀ : Type u} [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing l₀] [LieAlgebra ℂ l₀] {R : GKCoordinates B₀ l₀} [R.Presentation]
    (J J' : Representations.Cochain.{u} R) (e : ∀ n, J.term n ≅ J'.term n)
    (V : ℕ → Type u) (d : ∀ n, V n → V (n + 1))
    (a : ∀ n, (J.term n).V → V n) (b : ∀ n, (J'.term n).V → V n)
    (hb : ∀ n, Function.Injective (b n))
    (hd : ∀ n z, a (n + 1) (J.d n z) = d n (a n z))
    (hd' : ∀ n z, b (n + 1) (J'.d n z) = d n (b n z))
    (he : ∀ n z, b n (linearMap (e n).hom z) = a n z) :
    J.toCategorical ≅ J'.toCategorical := by
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro n m hnm
  change n + 1 = m at hnm
  subst m
  rw [Cochain.toCategorical_d, Cochain.toCategorical_d]
  apply hom_ext
  apply LinearMap.ext
  intro z
  apply hb (n + 1)
  exact (hd' n (linearMap (e n).hom z)).trans
    ((congrArg (d n) (he n z)).trans ((he (n + 1) (J.d n z)).trans (hd n z)).symm)

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

set_option hygiene false in
local notation "C" => Representations.{u} Q.parabolicPair
set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
set_option hygiene false in
local notation "A" => Representations.{u} P.pairCoordinates
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation "j" => LieSubalgebra.inclusion Q.levi_le_parabolic
local notation "W" => Q.radicalLeviModule hB
local notation "T" n => exteriorPowerModule hB W n
local notation "adRad" => (LieAlgebra.ad ℂ Q.u).toLinearMap
local notation "ρ" X => ((X).action.comp (i)).toLinearMap
local notation "Ret" => restrictLieFunctor (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint
local notation "Y" X => (Ret).obj X

private local instance parabolicRadicalFinite : FiniteDimensional ℂ (W).V :=
  inferInstanceAs (FiniteDimensional ℂ Q.u)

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
def parabolicNilradicalComplex (X : C) : Representations.Cochain.{u} Q.leviPair := by
  refine cochainPairComplex hB W (Y X) (ρ X) adRad (fun (y z : Q.u) ↦ (lie_skew z y).symm)
    ?_ (fun (y z t : Q.u) ↦ leibniz_lie y z t) ?_ ?_ ?_ ?_
  · intro y₀ z₀ v
    let y : Q.u := y₀
    let z : Q.u := z₀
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
    let a : Module.End ℂ Q.u := Q.radicalAction ((j) x)
    have ha (v : Q.u) : Q.u.incl (a v) = ⁅Q.l.incl x, Q.u.incl v⁆ :=
      Q.radical_lie ((j) x) v
    apply Subtype.ext
    change Q.u.incl (a ⁅y', z'⁆) = Q.u.incl (⁅a y', z'⁆ + ⁅y', a z'⁆)
    rw [map_add, LieHom.map_lie, LieHom.map_lie, ha, LieHom.map_lie, ha, ha]
    exact leibniz_lie (Q.l.incl x) (Q.u.incl y') (Q.u.incl z')
  · intro p y v
    rw [show (Y X).coaction = X.coaction from
      inflate_coaction (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint X,
      radicalLeviModule_coaction]
    let v' : X.V := v
    change atPoint p X.coaction (X.action ((i) y) v') =
      X.action ((i) (atPoint p Q.radicalCoaction y)) (atPoint p X.coaction v')
    exact (X.atPoint_action p ((i) y) v').trans
      (congrArg (fun z : Q.q ↦ X.action z (atPoint p X.coaction v'))
        (Q.parabolic_radical_atPoint p y))
  · intro p y z
    let y' : Q.u := y
    let z' : Q.u := z
    rw [radicalLeviModule_coaction]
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

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor

set_option maxHeartbeats 430000 in
private def termRestrictionIso (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    cochainPairTerm hB W (Q.leviRestriction X) n ≅
      cochainPairTerm hB W (Y (Q.parabolicRestriction.obj X)) n :=
  tensorRestrictionTriangle (S := Q.ambientPair) (M := Q.parabolicPair) (U := Q.leviPair)
    Q.l.incl Q.levi_inclusion Q.levi_adjoint (j) Q.parabolicLevi_inclusion
    Q.parabolicLevi_adjoint Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint
    (fun _ ↦ rfl) hB X (finiteDualModule hB (T n))

end

section

set_option maxRecDepth 2048
set_option maxHeartbeats 150000

local notation "J₁" X => Q.nilradicalComplexAtLevi hB X
local notation "J₂" X => PComplex (Q.parabolicRestriction.obj X)

set_option Elab.async false
set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions
set_option allowUnsafeReducibility true in
attribute [local reducible] cochainPairComplex nilradicalComplexAtLevi parabolicNilradicalComplex

/-- Evaluation after restriction, with the same space of coefficients. -/
private def restrictedEvaluation (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    ((J₂ X).term n).V ≃ₗ[ℂ] LieCochain.Cochain Q.u X.V n :=
  E (Q.parabolicRestriction.obj X) n

private def complexTermIso (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    (J₁ X).term n ≅ (J₂ X).term n :=
  Q.termRestrictionIso hB X n

/-- The identification on terms preserves the alternating cochain. -/
private theorem termRestriction_eval (X : Representations.{u} Q.ambientPair)
    (n : ℕ) (z : ((J₁ X).term n).V) :
    Q.restrictedEvaluation hB X n (linearMap (Q.complexTermIso hB X n).hom z) =
      Q.nilradicalCochainEval hB X n z := by
  let _ : FiniteDimensional ℂ (W).V := Q.parabolicRadicalFinite hB
  exact restrictionTriangle_cochains (S := Q.ambientPair) (M := Q.parabolicPair) (U := Q.leviPair)
    Q.l.incl Q.levi_inclusion Q.levi_adjoint (j) Q.parabolicLevi_inclusion
    Q.parabolicLevi_adjoint Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint
    (fun _ ↦ rfl) hB X W n z

/-- Restricting through the parabolic leaves the coefficient action of
the nilradical unchanged. -/
private theorem action_restricted_to_nilradical (X : Representations.{u} Q.ambientPair) :
    (ρ (Q.parabolicRestriction.obj X)) = (X.action.comp Q.u.incl).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

private theorem restricted_differential_eval (X : Representations.{u} Q.ambientPair)
    (n : ℕ) (z : ((J₂ X).term n).V) :
    Q.restrictedEvaluation hB X (n + 1) ((J₂ X).d n z) =
      LieCochain.differential (X.action.comp Q.u.incl).toLinearMap adRad n
        (Q.restrictedEvaluation hB X n z) :=
  (Q.parabolicNilradicalEval_d hB (Q.parabolicRestriction.obj X) n z).trans
    (congrArg (fun a : Q.u →ₗ[ℂ] Module.End ℂ X.V ↦
      LieCochain.differential a adRad n (Q.restrictedEvaluation hB X n z))
      (Q.action_restricted_to_nilradical X))

private def restrictionCochainIso (X : Representations.{u} Q.ambientPair) :
    (J₁ X).toCategorical ≅ (J₂ X).toCategorical :=
  cochainIsoOfEvaluation (J₁ X) (J₂ X) (Q.complexTermIso hB X)
    (LieCochain.Cochain Q.u X.V)
    (fun n ↦ ⇑(LieCochain.differential (X.action.comp Q.u.incl).toLinearMap adRad n))
    (fun n ↦ ⇑(Q.nilradicalCochainEval hB X n))
    (fun n ↦ ⇑(Q.restrictedEvaluation hB X n))
    (fun n ↦ (Q.restrictedEvaluation hB X n).injective)
    (Q.nilradicalCochainEval_d hB X) (Q.restricted_differential_eval hB X)
    (Q.termRestriction_eval hB X)

open private termFunctor from ClassicalFPP.NilradicalCohomologyExactSequence

private theorem termRestriction_naturality {X X' : Representations.{u} Q.ambientPair}
    (f : X ⟶ X') (n : ℕ) :
    (termFunctor Q hB n).map f ≫ (Q.complexTermIso hB X' n).hom =
      (Q.complexTermIso hB X n).hom ≫ (F n).map (Q.parabolicRestriction.map f) := by
  apply hom_ext
  apply LinearMap.ext
  intro z
  apply (Q.restrictedEvaluation hB X' n).injective
  have h₁ := (Q.termRestriction_eval hB X' n
    (linearMap ((termFunctor Q hB n).map f) z)).trans (Q.nilradicalTerm_map_eval hB f n z)
  have h₂ := Q.parabolicNilradicalTerm_map_eval hB (Q.parabolicRestriction.map f) n
    (linearMap (Q.complexTermIso hB X n).hom z)
  have h₃ := congrArg (fun w : LieCochain.Cochain Q.u X.V n ↦
    (linearMap f).compAlternatingMap w) (Q.termRestriction_eval hB X n z)
  exact h₁.trans (h₂.trans h₃).symm

/-- Lie restriction to the parabolic gives the actual nilradical
cochain complex with its unchanged Levi action. -/
def nilradicalComplexRestrictionIso :
    Q.nilradicalComplexAtLeviFunctor hB ≅ Q.parabolicRestriction ⋙ (Eₚ) := by
  refine NatIso.ofComponents (Q.restrictionCochainIso hB) ?_
  intro X X' f
  apply HomologicalComplex.hom_ext
  intro n
  exact Q.termRestriction_naturality hB f n

end

private def counitOnComplexes {D₁ D₂ D₃ D₄ : Type*}
    [Category D₁] [Category D₂] [Category D₃] [Category D₄]
    (G : D₁ ⥤ D₂) (R : D₂ ⥤ D₃) (P₀ : D₃ ⥤ D₁)
    (J : D₃ ⥤ D₄) (K : D₁ ⥤ D₄) (a : J ⟶ P₀ ⋙ K) (ε : G ⋙ R ⋙ P₀ ⟶ 𝟭 D₁) :
    G ⋙ R ⋙ J ⟶ K :=
  Functor.whiskerLeft G (Functor.whiskerLeft R a) ≫
    (Functor.associator G (R ⋙ P₀) K).inv ≫
    Functor.whiskerRight ε K ≫ (Functor.leftUnitor K).hom

local notation "Res" => restrictCompactFunctor Q.compactPairRestriction
local notation "Coind" => Q.parabolicZuckermanCoinduction

/-- The parabolic coinduction counit induces a natural comparison on
the actual nilradical cochain complexes. -/
def parabolicNilradicalCounit :
    ((Coind) ⋙ (Res) ⋙ Q.nilradicalComplexAtLeviFunctor hB) ⟶ (Eₚ) :=
  counitOnComplexes (Coind) (Res) Q.parabolicRestriction (Q.nilradicalComplexAtLeviFunctor hB)
    (Eₚ) (Q.nilradicalComplexRestrictionIso hB).hom Q.parabolicZuckermanCoinductionCounit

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
      Q.nilradicalCochainEval hB V n z := Q.termRestriction_eval hB V n z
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
  letI : (Ret).PreservesHomology := Functor.preservesHomology_of_map_exact (Ret) (by
    intro S h
    apply shortComplex_exact_of_range
    exact (shortComplex_exact_iff_range S).mp h)
  exact preservesHomology_comp (Ret) (tensorRight (finiteDualModule hB (T n)) hB)

/-- Applying any fixed exterior-degree term to an injective
resolution preserves its augmented quasi-isomorphism. -/
theorem parabolicNilradicalTerm_resolution_quasiIso {X : C}
    (I : CategoryTheory.InjectiveResolution X) (n : ℕ) :
    QuasiIso (((F n).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) := by
  letI : (F n).PreservesHomology := Q.parabolicNilradicalTerm_preservesHomology hB n
  infer_instance

local notation "s" => ComplexShape.up ℕ
local notation "BC" => HomologicalComplex₂ L (s) (s)

attribute [local instance] Representations.hasTotal_natCochain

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
