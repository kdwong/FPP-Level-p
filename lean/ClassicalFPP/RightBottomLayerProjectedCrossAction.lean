import ClassicalFPP.RightInductionCrossCoefficientEvaluation
import ClassicalFPP.RightBottomLayerExtremalCochain

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct


namespace HomologicalComplex

/-- When the two adjacent differentials vanish, the canonical
identification of cohomology with cochains commutes with a cochain map. -/
theorem homologyIso_cochains_naturality_of_isIso
    {V : Type*} [Category V] [HasZeroMorphisms V] [CategoryWithHomology V]
    {c : ComplexShape ℕ} {K L : HomologicalComplex V c}
    (f : K ⟶ L) (n : ℕ)
    [IsIso (K.homologyπ n)] [IsIso (K.iCycles n)]
    [IsIso (L.homologyπ n)] [IsIso (L.iCycles n)] :
    homologyMap f n ≫ inv (L.homologyπ n) ≫ L.iCycles n =
      inv (K.homologyπ n) ≫ K.iCycles n ≫ f.f n := by
  apply (cancel_epi (K.homologyπ n)).mp
  rw [← Category.assoc (K.homologyπ n) (homologyMap f n),
    homologyπ_naturality, Category.assoc, IsIso.hom_inv_id_assoc,
    IsIso.hom_inv_id_assoc, cyclesMap_i]

end HomologicalComplex

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- Restriction of the Lie action does not change the compact action.
A compact intertwiner into the restriction thus has the same underlying
linear map into the original module. -/
private def unrestrictTarget {B g h E : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [AddCommGroup E] [Module ℂ E]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (Z : Representations.{u} P) (c : TauCeti.Comodule ℂ B E)
    (f : linearIntertwiners c ((restrictLieFunctor j hj ha).obj Z).coaction) :
    linearIntertwiners c Z.coaction :=
  homAlongCoaction (a := c) rfl (restrictLieFunctor_coaction j hj ha Z) f

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions
set_option backward.isDefEq.respectTransparency false

/-- Uncurrying a compact intertwiner commutes with restriction of the Lie
action. Equivariance follows by evaluating the contragredient action at
the inverse compact group element. -/
private def untransposeCompact {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hB : AlgebraicPointsSeparate B) (W : Representations.{u} Q) (T Y : Representations.{u} P)
    [FiniteDimensional ℂ T.V]
    (f : linearIntertwiners W.coaction ((tensorRight (finiteDualModule hB T) hB).obj Y).coaction) :
    linearIntertwiners
      (tensorProduct W ((restrictLieFunctor j hj ha).obj T) hB).coaction Y.coaction := by
  let S := (restrictLieFunctor j hj ha).obj T
  let G := tensorRight (finiteDualModule hB T) hB
  let _ := W.coaction
  let _ := (G.obj Y).coaction
  let _ := (tensorProduct W S hB).coaction
  let _ := Y.coaction
  let m := TensorProduct.lift ((tensorDualEval hB T Y).toLinearMap.comp f.toLinearMap)
  have hm (v : W.V) (t : T.V) : m (v ⊗ₜ[ℂ] t) = tensorDualEval hB T Y (f v) t := rfl
  refine ⟨m, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p z
  let q : WithConv (B →ₐ[ℂ] ℂ) := WithConv.toConv p
  have hc : m.comp (atPoint q.ofConv (tensorProduct W S hB).coaction) =
      (atPoint q.ofConv Y.coaction).comp m := by
    apply TensorProduct.ext'
    intro v t
    change m (atPoint q.ofConv (tensorProduct W S hB).coaction (v ⊗ₜ[ℂ] t)) = _
    have e : f (atPoint q.ofConv W.coaction v) =
        atPoint q.ofConv (G.obj Y).coaction (f v) :=
      (atPoint_natural q.ofConv (c := W.coaction) (d := (G.obj Y).coaction)
        f.toLinearMap f.map_coact v).symm
    have es : atPoint q.ofConv S.coaction t = atPoint q.ofConv T.coaction t :=
      congrArg (fun c : TauCeti.Comodule ℂ B T.V ↦ atPoint q.ofConv c t)
        (restrictLieFunctor_coaction j hj ha T)
    rw [tensorProduct_atPoint, hm, e, es, tensorDualEval_atPoint,
      ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
    rfl
  exact LinearMap.congr_fun hc z

end

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hfull" => Q.compactLeviTangentPair_full hC hB
local notation "r" => Q.compactLiePairRestriction hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "ResL" => restrictLieFunctor (H).incl (hinc) (hi)
local notation "U" => (ResK).obj
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation "W" => relativeExteriorGKModule (H) (M) (L) (hP) (hi) hB (hinc) (hder)
local notation:max "T₀" T:arg => restrictCompact (r) T
local notation:max "Tₗ" T:arg => (ResL).obj (T₀ T)
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB
set_option hygiene false in
local notation:max "X" Z:arg => Q.normalizedCoinduced.{u, u, u} Z
local notation:max "Y" Z:arg => (ResM).obj (X Z)
local notation:max "ε" Z:arg => Q.normalizedCoinductionCounit Z
local notation:max "ρ" Z:arg => UniversalEnvelopingAlgebra.lift ℂ (Q.normalizedLevi Z).action
local notation "π" => Q.envelopingProjection
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

local instance (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    FiniteDimensional ℂ ((restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hp)
      (P.compactLiePair_adjoint hp)).obj
      (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

local instance {g h : Type u} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P₁ : GKCoordinates B g} [P₁.Presentation] {P₂ : GKCoordinates B h} [P₂.Presentation]
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp P₂.inclusion = P₁.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp P₂.adjoint.coact = P₁.adjoint.coact.comp j.toLinearMap)
    (E : Representations.{u} P₁) [FiniteDimensional ℂ E.V] :
    FiniteDimensional ℂ ((restrictLieFunctor j hj ha).obj E).V :=
  inferInstanceAs (FiniteDimensional ℂ E.V)

local instance {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P₁ : GKCoordinates A g} [P₁.Presentation] (E E' : Representations.{u} P₁) (hp : AlgebraicPointsSeparate A)
    [FiniteDimensional ℂ E.V] [FiniteDimensional ℂ E'.V] :
    FiniteDimensional ℂ (tensorProduct E E' hp).V :=
  inferInstanceAs (FiniteDimensional ℂ (E.V ⊗[ℂ] E'.V))

variable {T T' : Representations.{u} (P.compactLiePair C.ambientPoints)}
  [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]

local notation:max "Φ" Z:arg => (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB (X Z)) ≫
  (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app (Y Z)
local notation:max "Ψ" Z:arg b:arg => tensorRightFactorMap hB (Y Z)
  (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))
local notation:max "Rel" Z:arg T:arg => relativePairCochains (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) ((G T).obj (Y Z))
local notation:max "e" Z:arg T:arg => relativePairCochainHomEquiv (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) ((G T).obj (Y Z))
local notation:max "F" T:arg n:arg => tensorProduct ((W) n) (Tₗ T) hB

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions
set_option maxHeartbeats 320000

/-- Uncurrying a relative cochain gives a compact Levi map from the
exterior coefficient tensored with the compact type to normalized
coinduction. -/
def relativeCochain_tensorEvaluation (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (z : Rel Z T n) :
    letI := (F T n).coaction
    letI := (X Z).coaction
    Hom ℂ B (F T n).V (X Z).V := by
  let _ := (F T n).coaction
  let _ := (X Z).coaction
  let _ : FiniteDimensional ℂ (T₀ T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  exact unrestrictTarget P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC) (X Z) (F T n).coaction
    (untransposeCompact (H).incl (hinc) (hi) hB ((W) n) (T₀ T) (Y Z) ((e Z T n).symm z))

set_option maxHeartbeats 520000 in
theorem relativeCochain_tensorEvaluation_tmul (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (z : Rel Z T n) (w : ((W) n).V) (v : T.V) :
    letI := (F T n).coaction
    letI := (X Z).coaction
    C.relativeCochain_tensorEvaluation Z n z (w ⊗ₜ[ℂ] v) =
      tensorDualEval hB (T₀ T) (Y Z) (((e Z T n).symm z) w) v := rfl

end

set_option maxHeartbeats 1400000 in
private theorem relativeCochain_tensorEvaluation_generator
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re)
    (n : ℕ) (z : Rel Z T n) (w : ((W) n).V)
    (t : T.V) :
    let y := tensorDualEval hB (T₀ T) (Y Z) (((e Z T n).symm z) w) t
    let j := compactLieInducedGenerator Q.oppositeParabolic
      ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
    y = linearMap (Q.normalizedOppositeToCoinduced Z) (j ((ε Z) y)) := by
  let _ := (F T n).coaction
  let _ := (X Z).coaction
  let j := compactLieInducedGenerator Q.oppositeParabolic
    ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
  let k : (X Z).V →ₗ[ℂ] (X Z).V :=
    (linearMap (Q.normalizedOppositeToCoinduced Z)).comp (j.comp (ε Z))
  let p := C.relativeCochain_tensorEvaluation Z n z
  have he := C.relativeCochain_factor_through_normalizedGenerators Z s hs T hT μ v hv
    hcart hpos hbound n p
  have ht := C.relativeCochain_tensorEvaluation_tmul Z n z w t
  have h : p (w ⊗ₜ[ℂ] t) = k (p (w ⊗ₜ[ℂ] t)) := LinearMap.congr_fun he (w ⊗ₜ[ℂ] t)
  exact ht.symm.trans (h.trans (congrArg k ht))

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 7000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the extremal relative cochains, the inducing counit evaluates a
compact cross-type Lie action by the relative PBW projection. -/
theorem relativeCochain_crossAction_projected
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re)
    (n : ℕ) (z : Rel Z T n) (w : ((W) n).V)
    (b : T' ⟶ tensorProduct T (U) hC) (v' : T'.V) :
    let φ := Φ Z ≫ Ψ Z b
    let f := (ε Z).comp (tensorDualEval hB (T₀ T) (Y Z) (((e Z T n).symm z) w))
    (ε Z) (tensorDualEval hB (T₀ T') (Y Z)
        (linearMap φ (((e Z T n).symm z) w)) v') =
      TensorProduct.lift
        ((LinearMap.flip ((ρ Z).toLinearMap.comp ((π).comp (ι).toLinearMap))).comp f)
        (linearMap b v') := by
  dsimp only
  let e₀ := (e Z T n).symm z
  let y := tensorDualEval hB (T₀ T) (Y Z) (e₀ w)
  let f := (ε Z).comp y
  have hy := C.relativeCochain_tensorEvaluation_generator Z s hs hT μ v hv hcart hpos hbound n z w
  have heval := Q.cohomologicalCompactCrossCoefficient_eval hC hB (X Z) b (e₀ w) v'
  have h :
      (ε Z).comp (TensorProduct.lift (LinearMap.flip (X Z).action.toLinearMap ∘ₗ y)) =
        TensorProduct.lift
          ((LinearMap.flip ((ρ Z).toLinearMap.comp ((π).comp (ι).toLinearMap))).comp f) := by
    apply TensorProduct.ext'
    intro t x
    change (ε Z) ((X Z).action x (y t)) = (ρ Z) ((π) (ι x)) (f t)
    let j := compactLieInducedGenerator Q.oppositeParabolic
      ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
    have ht : y t = linearMap (Q.normalizedOppositeToCoinduced Z) (j (f t)) := hy t
    have hε := Q.normalizedCoinductionCounit_act_generator Z (ι x) (f t)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hε
    exact (congrArg (fun a ↦ (ε Z) ((X Z).action x a)) ht).trans hε
  exact (congrArg (ε Z) heval).trans (LinearMap.congr_fun h (linearMap b v'))

/-- For a matching compact type, relative cochains with normalized
coinduced coefficients vanish in each degree other than the induction
degree. -/
theorem relativeCochain_eq_zero_off_induction_degree
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re)
    (n : ℕ) (hn : n ≠ Q.degree) (z : Rel Z T n) : z = 0 := by
  let _ := (F T n).coaction
  let _ := (X Z).coaction
  let _ := ((W) n).coaction
  let _ := ((G T).obj (Y Z)).coaction
  let t := C.tangent C.compactGrading
  let A : Module.End ℂ (F T n).V := coactComponent (tangentFunctional B t)
  let B₀ : Module.End ℂ (X Z).V := coactComponent (tangentFunctional B t)
  let p := C.relativeCochain_tensorEvaluation Z n z
  have hUpperTensor :=
    C.relativeExteriorTensor_grading_upper T hT μ v hv hcart hpos s hbound n
  obtain ⟨hdiag, _, htop⟩ := hUpperTensor
  have hlow := (Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hs).2.1
  have hp : p.toLinearMap = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hdiag]
    apply iSup_le
    intro a w hw
    by_cases ha : s.re ≤ a.re
    · rw [htop a ha hn] at hw
      rw [(Submodule.mem_bot ℂ).mp hw]
      exact (LinearMap.ker p.toLinearMap).zero_mem
    · have he : p w ∈ B₀.eigenspace a := by
        apply Module.End.mem_eigenspace_iff.mpr
        have h := differential_natural t p w
        change B₀ (p w) = p (A w) at h
        rw [Module.End.mem_eigenspace_iff.mp hw, map_smul] at h
        exact h
      rw [hlow a (lt_of_not_ge ha)] at he
      exact (Submodule.mem_bot ℂ).mp he
  apply (e Z T n).symm.injective
  rw [map_zero]
  apply Hom.ext
  intro w
  apply (tensorDualEval hB (T₀ T) (Y Z)).injective
  apply LinearMap.ext
  intro v₀
  rw [← C.relativeCochain_tensorEvaluation_tmul Z n z w v₀]
  exact (LinearMap.congr_fun hp (w ⊗ₜ[ℂ] v₀)).trans
    (LinearMap.congr_fun (map_zero (tensorDualEval hB (T₀ T) (Y Z))) v₀).symm

local notation:max "Complex" Z:arg T:arg => relativePairCochainComplex (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) ((G T).obj (Y Z)) (hfull)

/-- When the adjacent terms vanish, both maps from the cycle object
are isomorphisms. -/
theorem relativeCohomology_inductionCochains_isIso
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re) :
    IsIso ((Complex Z T).homologyπ Q.degree) ∧ IsIso ((Complex Z T).iCycles Q.degree) := by
  let J := Complex Z T
  let n := Q.degree
  have hzero (i : ℕ) (hne : i ≠ n) : IsZero (J.X i) := by
    letI : Subsingleton (J.X i) := ⟨fun u w ↦
      (C.relativeCochain_eq_zero_off_induction_degree Z s hs hT μ v hv hcart hpos hbound i hne u).trans
        (C.relativeCochain_eq_zero_off_induction_degree Z s hs hT μ v hv hcart hpos hbound i hne w).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  have hnext : J.d n (n + 1) = 0 := (hzero (n + 1) (by omega)).eq_of_tgt _ _
  have hprev : J.d (n - 1) n = 0 := by
    by_cases hn : n = 0
    · rw [hn]
      exact J.shape _ _ (by simp)
    · exact (hzero (n - 1) (by omega)).eq_of_src _ _
  have hindex (j : ℕ) : (ComplexShape.up ℕ).prev j = j - 1 := by
    cases j with
    | zero => exact CochainComplex.prev_nat_zero
    | succ j => exact CochainComplex.prev_nat_succ j
  exact ⟨J.isIso_homologyπ (n - 1) n (hindex n) hprev,
    J.isIso_iCycles n (n + 1) (CochainComplex.next ℕ n) hnext⟩


/-- For a matching compact type, every relative cochain in the
induction degree represents a unique cohomology class. -/
def relativeCohomologyIso_inductionCochains
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re) :
    (Complex Z T).homology Q.degree ≅ (Complex Z T).X Q.degree := by
  have h := C.relativeCohomology_inductionCochains_isIso Z s hs hT μ v hv hcart hpos hbound
  let _ := h.1
  let _ := h.2
  exact (asIso ((Complex Z T).homologyπ Q.degree)).symm ≪≫
    asIso ((Complex Z T).iCycles Q.degree)


/-- The cohomology class of a cross-type action is represented by the
cochain obtained by applying the coefficient morphism to the original
cochain. -/
theorem relativeCohomology_inductionCochains_crossAction
    (Z : Representations.{u} Q.leviPair)
    (E : (Complex Z T).homology Q.degree ≅ (Complex Z T).X Q.degree)
    (E' : (Complex Z T').homology Q.degree ≅ (Complex Z T').X Q.degree)
    [IsIso ((Complex Z T).homologyπ Q.degree)] [IsIso ((Complex Z T).iCycles Q.degree)]
    [IsIso ((Complex Z T').homologyπ Q.degree)] [IsIso ((Complex Z T').iCycles Q.degree)]
    (hE : E.hom = inv ((Complex Z T).homologyπ Q.degree) ≫ (Complex Z T).iCycles Q.degree)
    (hE' : E'.hom = inv ((Complex Z T').homologyπ Q.degree) ≫ (Complex Z T').iCycles Q.degree)
    (b : T' ⟶ tensorProduct T (U) hC)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction Q.degree Z)) :
    let c := Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB
      C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    let act := compactHom_adjointAction (P.compactLiePair_full hC) P.k.incl
      (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
      P.preservesBracket P.adjoint_differential hC
    let φ := Φ Z ≫ Ψ Z b
    E'.hom ((c T' Z Q.degree).hom (b ≫ act f)) =
      relativePairCoefficientMap (H) (M) (L) (hP) (hi) hB (hinc) (hder) (hfull)
        φ Q.degree (E.hom ((c T Z Q.degree).hom f)) := by
  dsimp only
  let φ := Φ Z ≫ Ψ Z b
  let cochainMap : Complex Z T ⟶ Complex Z T' :=
    relativePairCoefficientCochainMap (H) (M) (L) (hP) (hi) hB (hinc) (hder) (hfull) φ
  let c := Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
  have h := Q.rightCohomologicalInduction_compactHom_crossAction hC hB
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Z Q.degree T T' b f
  have hnat : HomologicalComplex.homologyMap cochainMap Q.degree ≫ E'.hom = E.hom ≫ cochainMap.f Q.degree := by
    rw [hE, hE', Category.assoc]
    exact HomologicalComplex.homologyIso_cochains_naturality_of_isIso
      («K» := Complex Z T) («L» := Complex Z T') cochainMap Q.degree
  exact (congrArg (fun x ↦ E'.hom x) h).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) ((c T Z Q.degree).hom f))



set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the boundary grading, evaluation of any enveloping operator on a
relative cochain is evaluation of its relative PBW projection on the
normalized inducing coefficient. -/
theorem relativeCochain_envelopingCrossValue_projected
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re +
        (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re)
    (n : ℕ) (z : Rel Z T n) (w : ((W) n).V)
    (t : T.V ⊗[ℂ] UniversalEnvelopingAlgebra ℂ 𝔤) :
    let y := tensorDualEval hB (T₀ T) (Y Z) (((e Z T n).symm z) w)
    let f := (ε Z).comp y
    (ε Z) (TensorProduct.lift
      (LinearMap.flip (UniversalEnvelopingAlgebra.lift ℂ (X Z).action).toLinearMap ∘ₗ y) t) =
      TensorProduct.lift
        (LinearMap.flip ((ρ Z).toLinearMap.comp (π)) ∘ₗ f) t := by
  dsimp only
  let y := tensorDualEval hB (T₀ T) (Y Z) (((e Z T n).symm z) w)
  let f := (ε Z).comp y
  have hy := C.relativeCochain_tensorEvaluation_generator Z s hs hT μ v hv hcart hpos hbound n z w
  have h :
      (ε Z).comp (TensorProduct.lift
        (LinearMap.flip (UniversalEnvelopingAlgebra.lift ℂ (X Z).action).toLinearMap ∘ₗ y)) =
      TensorProduct.lift
        (LinearMap.flip ((ρ Z).toLinearMap.comp (π)) ∘ₗ f) := by
    apply TensorProduct.ext'
    intro t a
    change (ε Z) ((UniversalEnvelopingAlgebra.lift ℂ (X Z).action) a (y t)) =
      (ρ Z) ((π) a) (f t)
    have ht : y t = _ := hy t
    rw [ht]
    exact Q.normalizedCoinductionCounit_act_generator Z a (f t)
  exact LinearMap.congr_fun h t

end ClassicalFPP.BottomLayerCartan
