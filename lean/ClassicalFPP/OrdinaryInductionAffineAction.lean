import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.SectionThreeAlgebraicDeformation

/-! Compact evaluation and affine dependence for ordinary algebraic induction. -/

noncomputable section

open CategoryTheory Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{u} L)

local notation "p" => N.parabolicData.parabolic
local notation "I" χ:max => ((N.parameterFunctor χ hP).obj Z)
local notation "ev" χ:max => (N.parameterEvaluation hP χ Z)

omit hP Z in
/-- The parabolic split differential extends uniquely by zero on the
compact Lie algebra. The actual compact inducing tangent identifies the
intersection, on which the split character is trivial. -/
theorem exists_splitDifferentialExtension
    {a : Type u} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
    (ν : Module.Dual ℂ a)
    (hspan : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hintersection : ∀ X : p, X.val ∈ P.inclusion.range →
      X ∈ N.parabolicData.parabolicPair.inclusion.range) :
    ∃! ζ : Module.Dual ℂ g,
      (∀ X : p, ζ X.val = ν (S.projection X)) ∧ (∀ D, ζ (P.inclusion D) = 0) := by
  let F := (p).incl.toLinearMap.coprod P.inclusion.toLinearMap
  let ψ := (ν.comp S.projection).coprod
    (0 : AlgebraicGroupLieAlgebra ℂ A →ₗ[ℂ] ℂ)
  have hF : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    change LinearMap.range ((p).toSubmodule.subtype.coprod P.inclusion.toLinearMap) = ⊤
    rw [LinearMap.range_coprod, Submodule.range_subtype]
    exact hspan
  have hk : F.ker ≤ ψ.ker := by
    rintro ⟨X, D⟩ hD
    change X.val + P.inclusion D = 0 at hD
    have hX : X.val ∈ P.inclusion.range := by
      refine ⟨-D, ?_⟩
      rw [map_neg]
      calc
        -(P.inclusion D) = X.val + P.inclusion D - P.inclusion D := by rw [hD, zero_sub]
        _ = X.val := add_sub_cancel_right _ _
    obtain ⟨D', hD'⟩ := hintersection X hX
    change N.parabolicData.parabolicPair.inclusion D' = X at hD'
    change ν (S.projection X) + 0 = 0
    rw [add_zero, ← S.differential, ← hD', (S.character ν).tangent, S.compact_trivial]
    change Coalgebra.counit (D'.val (1 : B)) = 0
    simp
  let e := F.quotKerEquivOfSurjective hF
  let ζ := (F.ker.liftQ ψ hk).comp e.symm.toLinearMap
  have hζ (v) : ζ (F v) = ψ v := by
    change (F.ker.liftQ ψ hk) (e.symm (F v)) = ψ v
    rw [← LinearMap.quotKerEquivOfSurjective_apply_mk F hF v, LinearEquiv.symm_apply_apply]
    rfl
  have hp (X : p) : ζ X.val = ν (S.projection X) := by
    have h := hζ (X, 0)
    change ζ (X.val + P.inclusion 0) = ν (S.projection X) + 0 at h
    simpa using h
  have hu (D) : ζ (P.inclusion D) = 0 := by
    have h := hζ (0, D)
    change ζ ((0 : g) + P.inclusion D) = ν (S.projection 0) + 0 at h
    simpa using h
  refine ⟨ζ, ⟨hp, hu⟩, ?_⟩
  intro φ ⟨hφp, hφu⟩
  apply LinearMap.ext
  intro x
  obtain ⟨⟨Y, D⟩, rfl⟩ := hF x
  change φ (Y.val + P.inclusion D) = ζ (Y.val + P.inclusion D)
  rw [map_add, map_add, hφp, hφu, hp, hu]

variable (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
  {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
  (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)

include hspan hκ in
/-- Evaluation on compact translates separates vectors of ordinary induction,
using the rational compact action. -/
theorem parameterEvaluation_separating_compact_translates
    (χ : PairCharacter N.parabolicData.parabolicPair) (x : (I χ).V)
    (hx : ∀ k, (ev χ) (((pointRepresentation (I χ).coaction).comp κ) k x) = 0) : x = 0 := by
  let π := (pointRepresentation (I χ).coaction).comp κ
  let F : (I χ).V →ₗ[ℂ] (K → Z.V) := LinearMap.pi fun k ↦ (ev χ).comp (π k)
  let R := F.ker
  have hR (k : K) (v : (I χ).V) (hv : v ∈ R) :
      atPoint (κ k).ofConv (I χ).coaction v ∈ R := by
    apply LinearMap.mem_ker.mpr
    funext j
    change (ev χ) (π j (π k v)) = 0
    rw [← Module.End.mul_apply, ← map_mul]
    exact congrFun (LinearMap.mem_ker.mp hv) (j * k)
  letI := (I χ).coaction
  let S := subcomoduleOfSeparatingPoints _ hκ (I χ).coaction R hR
  letI := S.instComodule
  let i : Hom ℂ A S (I χ).V := S.subtype
  have hei (v : S) : (ev χ) (i v) = 0 := by
    change (ev χ) v.val = 0
    have he := congrFun (LinearMap.mem_ker.mp (show v.val ∈ R from v.property)) (1 : K)
    change (ev χ) (π 1 v.val) = 0 at he
    simpa only [map_one, Module.End.one_apply] using he
  have hi := N.parameterEvaluation_compactMap_eq_zero hP χ Z hspan i hei
  have hxR : x ∈ R := LinearMap.mem_ker.mpr (funext hx)
  exact LinearMap.congr_fun hi ⟨x, hxR⟩

include hspan hκ in
/-- A compact identification preserving inducing evaluation realizes
the twist of ordinary induction by a character of the ambient pair.
The character is trivial on the compact group. -/
theorem parameterEvaluation_compactTransport_twist
    (χ₀ χ₁ : PairCharacter N.parabolicData.parabolicPair)
    (ψ : PairCharacter P) (hψ : (ψ.value : A) = 1)
    (hχ : ∀ X : p, χ₁.differential X - χ₀.differential X = ψ.differential X.val)
    (E : (I χ₀).V ≃ₗ[ℂ] (I χ₁).V)
    (hE : E.toLinearMap.rTensor A ∘ₗ (I χ₀).coact = (I χ₁).coact ∘ₗ E.toLinearMap)
    (he : ∀ x, (ev χ₁) (E x) = (ev χ₀) x) :
    (pairCharacterTwist ψ (I χ₀)).Intertwines (I χ₁) E.toLinearMap := by
  have hcompact : (pairCharacterTwist ψ (I χ₀)).coact = (I χ₀).coact := by
    exact congrArg (fun c : TauCeti.Comodule ℂ A (I χ₀).V ↦ c.coact)
      (twist_coaction_of_compact_value_one ψ (I χ₀) hψ)
  refine ⟨?_, by rw [hcompact]; exact hE.symm⟩
  intro X x'
  let x : (I χ₀).V := x'
  change E ((pairCharacterTwist ψ (I χ₀)).action X x) = (I χ₁).action X (E x)
  rw [pairCharacterTwist_action ψ (I χ₀) X x, map_add, map_smul]
  letI := (I χ₀).coaction
  letI := (I χ₁).coaction
  let j : Hom ℂ A (I χ₀).V (I χ₁).V := ⟨E.toLinearMap, hE⟩
  have hEval (Y : g) (u : (I χ₀).V) :=
    N.parameterEvaluation_action_sub_of_matched_compact_maps hP Z
      (Hom.id ℂ A (I χ₀).V) j (fun x ↦ (he x).symm) ψ.differential.toLinearMap hχ
      (fun D ↦ by rw [LieHom.coe_toLinearMap, ψ.tangent, hψ]; simp) hspan Y u
  have hInv (k : K) (Y : g) : ψ.differential (atPoint (κ k).ofConv P.adjoint Y) = ψ.differential Y := by
    change ψ.differential.toLinearMap (LinearMap.tensorComponent (κ k).ofConv.toLinearMap (P.adjoint.coact Y)) = _
    calc
      _ = LinearMap.tensorComponent (κ k).ofConv.toLinearMap
          (TensorProduct.map ψ.differential.toLinearMap LinearMap.id (P.adjoint.coact Y)) := by
        rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
      _ = _ := by
        change LinearMap.tensorComponent (κ k).ofConv.toLinearMap
          (ψ.differential.toLinearMap.rTensor A (P.adjoint.coact Y)) = _
        rw [ψ.adjoint, LinearMap.tensorComponent_tmul]
        simp
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hP Z hspan κ hκ χ₁
  intro k
  let Y := atPoint (κ k).ofConv P.adjoint X
  let u := atPoint (κ k).ofConv (I χ₀).coaction x
  have hNatural (w : (I χ₀).V) : atPoint (κ k).ofConv (I χ₁).coaction (E w) =
      E (atPoint (κ k).ofConv (I χ₀).coaction w) :=
    atPoint_natural (κ k).ofConv E.toLinearMap hE w
  change (ev χ₁) (atPoint (κ k).ofConv (I χ₁).coaction
    (E ((I χ₀).action X x) + ψ.differential X • E x - (I χ₁).action X (E x))) = 0
  simp only [map_sub, map_add, map_smul, hNatural, Representations.atPoint_action, he]
  have h := hEval Y u
  change (ev χ₁) ((I χ₁).action Y (E u)) - (ev χ₀) ((I χ₀).action Y u) =
    ψ.differential Y • (ev χ₀) u at h
  rw [hInv k X] at h
  change (ev χ₀) ((I χ₀).action Y u) + ψ.differential X • (ev χ₀) u - (ev χ₁) ((I χ₁).action Y (E u)) = 0
  exact sub_eq_zero.mpr ((add_comm _ _).trans (eq_sub_iff_add_eq.mp h.symm))

private def comoduleHomSub
    {U V : Type u} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
    (f g : Hom ℂ A U V) : Hom ℂ A U V :=
  ⟨f.toLinearMap - g.toLinearMap, by
    change (f.toLinearMap - g.toLinearMap).rTensor A ∘ₗ _ = _
    rw [LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    simpa only [LinearMap.rTensor_def] using congrArg₂ (· - ·) f.map_coact g.map_coact⟩

section Affine

/-- The action of the actual ordinary induced module transported to its
parameter-independent compact representation. -/
def parameterTransportedAction (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (E : ∀ t : ℂ, (I (χ 0)).V ≃ₗ[ℂ] (I (χ t)).V) (t : ℂ) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (I (χ 0)).V :=
  ((E t).symm.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp (I (χ t)).action

variable (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
variable (E : ∀ t : ℂ,
  ((N.parameterFunctor (χ 0) hP).obj Z).V ≃ₗ[ℂ] ((N.parameterFunctor (χ t) hP).obj Z).V)
variable (hE : ∀ t : ℂ,
  (E t).toLinearMap.rTensor A ∘ₗ ((N.parameterFunctor (χ 0) hP).obj Z).coact =
    ((N.parameterFunctor (χ t) hP).obj Z).coact ∘ₗ (E t).toLinearMap)
variable (he : ∀ (t : ℂ) (x : ((N.parameterFunctor (χ 0) hP).obj Z).V),
  (N.parameterEvaluation hP (χ t) Z) (E t x) = (N.parameterEvaluation hP (χ 0) Z) x)
variable (ζ : Module.Dual ℂ g)
variable (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
variable (hχ : ∀ (t : ℂ) (Y : N.parabolicData.parabolic),
  (χ t).differential Y - (χ 0).differential Y = t * ζ Y.val)


include hspan hE he in
/-- Compact transport carries the prescribed compact map at the initial
parameter to its lift with the same inducing evaluation. -/
theorem parameterTransportedAction_matches_compactMap
    {U : Type u} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (t : ℂ) (f₀ : letI := c; letI := (I (χ 0)).coaction; Hom ℂ A U (I (χ 0)).V)
    (f : letI := c; letI := (I (χ t)).coaction; Hom ℂ A U (I (χ t)).V)
    (hf : ∀ u, (ev (χ t)) (f u) = (N.parameterEvaluation hP (χ 0) Z) (f₀ u)) :
    ∀ u, E t (f₀ u) = f u := by
  letI := c
  letI := (I (χ 0)).coaction
  letI := (I (χ t)).coaction
  let b : Hom ℂ A (I (χ 0)).V (I (χ t)).V := ⟨(E t).toLinearMap, hE t⟩
  let j : Hom ℂ A U (I (χ t)).V := comoduleHomSub (b.comp f₀) f
  have hz := N.parameterEvaluation_compactMap_eq_zero hP (χ t) Z hspan j (by
    intro u
    change (ev (χ t)) (E t (f₀ u) - f u) = 0
    rw [map_sub, he, hf, sub_self])
  intro u
  exact sub_eq_zero.mp (LinearMap.congr_fun hz u)

set_option backward.isDefEq.respectTransparency false in
include hspan hE he hζ hχ in
/-- At the inducing fibre the difference of the transported actions is
the scalar given by the extended continuous differential. -/
theorem parameterTransportedAction_evaluation (t : ℂ) (X : g) (x : (I (χ 0)).V) :
    (N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E t) X x - (N.parameterTransportedAction hP Z χ E 0) X x) = (t * ζ X) • (N.parameterEvaluation hP (χ 0) Z) x := by
  letI := (I (χ 0)).coaction
  let j₀ : Hom ℂ A (I (χ 0)).V (I (χ 0)).V := Hom.id ℂ A (I (χ 0)).V
  letI := (I (χ t)).coaction
  have hdiff := N.parameterEvaluation_action_sub_of_matched_compact_maps hP Z j₀
    (show letI := (I (χ t)).coaction; Hom ℂ A (I (χ 0)).V (I (χ t)).V from
      ⟨(E t).toLinearMap, hE t⟩) (fun x ↦ (he t x).symm) (t • ζ) (hχ t)
    (fun k ↦ by simp [hζ k]) hspan X x
  have hzero (x : (I (χ 0)).V) : E 0 x = x := by
    exact parameterTransportedAction_matches_compactMap N hP Z hspan χ E hE he
      (I (χ 0)).coaction 0 j₀ j₀ (fun _ ↦ rfl) x
  have he' (y : (I (χ t)).V) : (N.parameterEvaluation hP (χ 0) Z) ((E t).symm y) = (ev (χ t)) y := by
    rw [← he t ((E t).symm y), LinearEquiv.apply_symm_apply]
  have hz' (y : (I (χ 0)).V) : (E 0).symm y = y := (E 0).injective (by
    rw [LinearEquiv.apply_symm_apply, hzero])
  rw [map_sub]
  change (N.parameterEvaluation hP (χ 0) Z) ((E t).symm ((I (χ t)).action X (E t x))) -
    (N.parameterEvaluation hP (χ 0) Z) ((E 0).symm ((I (χ 0)).action X (E 0 x))) = _
  rw [he', hz', hzero]
  exact hdiff

set_option backward.isDefEq.respectTransparency false in
include hE in
/-- Transport preserves the compact covariance of the infinitesimal action. -/
theorem parameterTransportedAction_covariant (v : ℂ) (k : K) (X : g) (x : (I (χ 0)).V) :
    let ρ := (pointRepresentation (I (χ 0)).coaction).comp κ
    ρ k ((N.parameterTransportedAction hP Z χ E v) X x) = (N.parameterTransportedAction hP Z χ E v) (atPoint (κ k).ofConv P.adjoint X) (ρ k x) := by
  intro ρ
  let ρv := (pointRepresentation (I (χ v)).coaction).comp κ
  have heq (w : (I (χ 0)).V) : ρv k (E v w) = E v (ρ k w) :=
    atPoint_natural (κ k).ofConv (c := (I (χ 0)).coaction) (d := (I (χ v)).coaction)
      (E v).toLinearMap (hE v) w
  have h (f : (I (χ v)).V) :
      ρ k ((E v).symm f) = (E v).symm (ρv k f) := by
    let y : (I (χ 0)).V := (E v).symm f
    have hy : E v y = f := (E v).apply_symm_apply f
    have hh : ρv k (E v y) = E v (ρ k y) := heq y
    have h' : ρv k f = E v (ρ k y) := (congrArg (fun z : (I (χ v)).V ↦ ρv k z) hy).symm.trans hh
    exact ((E v).symm_apply_eq.mpr h').symm
  change ρ k ((E v).symm ((I (χ v)).action X (E v x))) =
    (E v).symm ((I (χ v)).action (atPoint (κ k).ofConv P.adjoint X) (E v (ρ k x)))
  rw [h, ← heq]
  exact congrArg (E v).symm ((I (χ v)).atPoint_action (κ k).ofConv X (E v x))

include hE in
/-- The linear term of the transported action is compact covariant. -/
theorem parameterMovingAction_covariant (k : K) (X : g) (x : (I (χ 0)).V) :
    let ρ := (pointRepresentation (I (χ 0)).coaction).comp κ
    let Δ := (N.parameterTransportedAction hP Z χ E 1).toLinearMap - (N.parameterTransportedAction hP Z χ E 0).toLinearMap
    ρ k (Δ X x) = Δ (atPoint (κ k).ofConv P.adjoint X) (ρ k x) := by
  intro ρ Δ
  change ρ k ((N.parameterTransportedAction hP Z χ E 1) X x - (N.parameterTransportedAction hP Z χ E 0) X x) = _
  rw [map_sub, N.parameterTransportedAction_covariant hP Z κ χ E hE,
    N.parameterTransportedAction_covariant hP Z κ χ E hE]
  rfl

set_option backward.isDefEq.respectTransparency false in
include hspan hκ hE he hζ hχ in
/-- The transported infinitesimal action on the ordinary Harish–Chandra
module is affine in the continuous parameter. -/
theorem parameterTransportedAction_affine (t : ℂ) (X : g) (x : (I (χ 0)).V) :
    (N.parameterTransportedAction hP Z χ E t) X x = (N.parameterTransportedAction hP Z χ E 0) X x + t • ((N.parameterTransportedAction hP Z χ E 1) X x - (N.parameterTransportedAction hP Z χ E 0) X x) := by
  let ρ := (pointRepresentation (I (χ 0)).coaction).comp κ
  have hcov (v : ℂ) (k : K) (Y : g) (f : (I (χ 0)).V) :
      ρ k ((N.parameterTransportedAction hP Z χ E v) Y f) = (N.parameterTransportedAction hP Z χ E v) (atPoint (κ k).ofConv P.adjoint Y) (ρ k f) :=
    N.parameterTransportedAction_covariant hP Z κ χ E hE v k Y f
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hP Z hspan κ hκ (χ 0)
  intro k
  let Y := atPoint (κ k).ofConv P.adjoint X
  let f := ρ k x
  change (N.parameterEvaluation hP (χ 0) Z) (ρ k ((N.parameterTransportedAction hP Z χ E t) X x - ((N.parameterTransportedAction hP Z χ E 0) X x + t • ((N.parameterTransportedAction hP Z χ E 1) X x - (N.parameterTransportedAction hP Z χ E 0) X x)))) = 0
  simp only [map_sub, map_add, map_smul, hcov]
  have ht := N.parameterTransportedAction_evaluation hP Z hspan χ E hE he ζ hζ hχ t Y f
  have h1 := N.parameterTransportedAction_evaluation hP Z hspan χ E hE he ζ hζ hχ 1 Y f
  rw [map_sub] at ht h1
  simp only [one_mul] at h1
  change (N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E t) Y f) - ((N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E 0) Y f) + t • ((N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E 1) Y f) - (N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E 0) Y f))) = 0
  rw [h1, smul_smul, ← ht]
  abel

set_option backward.isDefEq.respectTransparency false in
include hspan hκ hE he hζ hχ in
/-- An invariant compact form at the untwisted parameter pairs the actual
ordinary infinitesimal actions at opposite real parameters. The form is
given by a linear functional on compact coefficient functions, and the
extended continuous differential is real on the real Lie algebra. -/
theorem parameterTransportedAction_opposite_pairing
    {g₀ : Type*} [AddCommGroup g₀] [Module ℝ g₀]
    (i : g₀ →ₗ[ℝ] g) (a : K → g₀ → g₀)
    (hi : ∀ k Y, atPoint (κ k).ofConv P.adjoint (i Y) = i (a k Y))
    (hreal : ∀ Y, (ζ (i Y)).im = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (Λ : (K → ℂ) →ₗ[ℂ] ℂ)
    (H : (I (χ 0)).V →ₗ⋆[ℂ] (I (χ 0)).V →ₗ[ℂ] ℂ)
    (hH : ∀ x y, H x y = Λ (fun k ↦ b
      ((N.parameterEvaluation hP (χ 0) Z) (((pointRepresentation (I (χ 0)).coaction).comp κ) k x))
      ((N.parameterEvaluation hP (χ 0) Z) (((pointRepresentation (I (χ 0)).coaction).comp κ) k y))))
    (h₀ : ∀ Y x y, H ((N.parameterTransportedAction hP Z χ E 0) (i Y) x) y + H x ((N.parameterTransportedAction hP Z χ E 0) (i Y) y) = 0) :
    ∀ (t : ℝ) Y x y, H ((N.parameterTransportedAction hP Z χ E (t : ℂ)) (i Y) x) y + H x ((N.parameterTransportedAction hP Z χ E (-(t : ℂ))) (i Y) y) = 0 := by
  let ρ := (pointRepresentation (I (χ 0)).coaction).comp κ
  let D (Y : g₀) := (N.parameterTransportedAction hP Z χ E 1) (i Y) - (N.parameterTransportedAction hP Z χ E 0) (i Y)
  have hDcov (k : K) (Y : g₀) (x : (I (χ 0)).V) : ρ k (D Y x) = D (a k Y) (ρ k x) := by
    change ρ k ((N.parameterTransportedAction hP Z χ E 1) (i Y) x - (N.parameterTransportedAction hP Z χ E 0) (i Y) x) = (N.parameterTransportedAction hP Z χ E 1) (i (a k Y)) (ρ k x) - (N.parameterTransportedAction hP Z χ E 0) (i (a k Y)) (ρ k x)
    rw [map_sub, N.parameterTransportedAction_covariant hP Z κ χ E hE,
      N.parameterTransportedAction_covariant hP Z κ χ E hE, hi]
  have heval (Y : g₀) (x : (I (χ 0)).V) : (N.parameterEvaluation hP (χ 0) Z) (D Y x) = ((ζ (i Y)).re : ℂ) • (N.parameterEvaluation hP (χ 0) Z) x := by
    change (N.parameterEvaluation hP (χ 0) Z) ((N.parameterTransportedAction hP Z χ E 1) (i Y) x - (N.parameterTransportedAction hP Z χ E 0) (i Y) x) = _
    have hz : ζ (i Y) = ((ζ (i Y)).re : ℂ) :=
      Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hreal Y)
    calc
      _ = (1 * ζ (i Y)) • (N.parameterEvaluation hP (χ 0) Z) x :=
        N.parameterTransportedAction_evaluation hP Z hspan χ E hE he ζ hζ hχ 1 (i Y) x
      _ = _ := by rw [one_mul]; exact congrArg (fun z : ℂ ↦ z • (N.parameterEvaluation hP (χ 0) Z) x) hz
  intro t Y x y
  have hsym := SectionThree.moving_action_symmetric_of_coefficient_functional ρ D a
    (fun Y ↦ (ζ (i Y)).re) (N.parameterEvaluation hP (χ 0) Z) hDcov heval b Λ H hH Y x y
  have hplus := N.parameterTransportedAction_affine hP Z hspan κ hκ χ E hE he ζ hζ hχ (t : ℂ) (i Y) x
  have hminus := N.parameterTransportedAction_affine hP Z hspan κ hκ χ E hE he ζ hζ hχ (-(t : ℂ)) (i Y) y
  simp only [hplus, hminus, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, map_smul,
    Complex.conj_ofReal]
  change H ((N.parameterTransportedAction hP Z χ E 0) (i Y) x) y + (t : ℂ) • H (D Y x) y +
    (H x ((N.parameterTransportedAction hP Z χ E 0) (i Y) y) + (-(t : ℂ)) • H x (D Y y)) = 0
  rw [hsym, neg_smul, add_add_add_comm, h₀, add_neg_cancel, add_zero]

set_option backward.isDefEq.respectTransparency false in
include hspan hκ hE he hζ hχ in
/-- The common compact form gives a separating pairing on the two actual
ordinary modules at parameters $1$ and $-1$. This is the pairing to compose
with the normalized opposite intertwiner. -/
theorem exists_ordinaryOppositePairing
    {g₀ : Type*} [AddCommGroup g₀] [Module ℝ g₀]
    (i : g₀ →ₗ[ℝ] g) (a : K → g₀ → g₀)
    (hi : ∀ k Y, atPoint (κ k).ofConv P.adjoint (i Y) = i (a k Y))
    (hreal : ∀ Y, (ζ (i Y)).im = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (Λ : (K → ℂ) →ₗ[ℂ] ℂ)
    (H : (I (χ 0)).V →ₗ⋆[ℂ] (I (χ 0)).V →ₗ[ℂ] ℂ) (hHpos : ∀ x ≠ 0, 0 < (H x x).re)
    (hH : ∀ x y, H x y = Λ (fun k ↦ b
      ((N.parameterEvaluation hP (χ 0) Z) (((pointRepresentation (I (χ 0)).coaction).comp κ) k x))
      ((N.parameterEvaluation hP (χ 0) Z) (((pointRepresentation (I (χ 0)).coaction).comp κ) k y))))
    (hK : ∀ k x y, H (((pointRepresentation (I (χ 0)).coaction).comp κ) k x)
      (((pointRepresentation (I (χ 0)).coaction).comp κ) k y) = H x y)
    (h₀ : ∀ Y x y, H ((N.parameterTransportedAction hP Z χ E 0) (i Y) x) y + H x ((N.parameterTransportedAction hP Z χ E 0) (i Y) y) = 0) :
    let ρ (t : ℂ) := (pointRepresentation (I (χ t)).coaction).comp κ
    ∃ B : (I (χ 1)).V →ₗ⋆[ℂ] (I (χ (-1))).V →ₗ[ℂ] ℂ,
      (∀ x y, B x y = Λ (fun k ↦ b ((ev (χ 1)) (ρ 1 k x)) ((ev (χ (-1))) (ρ (-1) k y)))) ∧
      B.SeparatingLeft ∧
      (∀ k x y, B (ρ 1 k x) (ρ (-1) k y) = B x y) ∧
      ∀ Y x y, B ((I (χ 1)).action (i Y) x) y + B x ((I (χ (-1))).action (i Y) y) = 0 := by
  intro ρ
  let ep : (I (χ 1)).V →ₗ[ℂ] (I (χ 0)).V := (E 1).symm.toLinearMap
  let en : (I (χ (-1))).V →ₗ[ℂ] (I (χ 0)).V := (E (-1)).symm.toLinearMap
  let H' : (I (χ 1)).V →ₗ⋆[ℂ] (I (χ 0)).V →ₗ[ℂ] ℂ := H.comp ep
  let B : (I (χ 1)).V →ₗ⋆[ℂ] (I (χ (-1))).V →ₗ[ℂ] ℂ :=
    H'.compl₂ en
  have hcov (t : ℂ) (k : K) (x : (I (χ 0)).V) :
      ρ t k (E t x) = E t (ρ 0 k x) :=
    atPoint_natural (κ k).ofConv (c := (I (χ 0)).coaction) (d := (I (χ t)).coaction)
      (E t).toLinearMap (hE t) x
  have hp (x : (I (χ 1)).V) : ∃ y : (I (χ 0)).V, E 1 y = x :=
    ⟨(E 1).symm x, (E 1).apply_symm_apply x⟩
  have hn (x : (I (χ (-1))).V) : ∃ y : (I (χ 0)).V, E (-1) y = x :=
    ⟨(E (-1)).symm x, (E (-1)).apply_symm_apply x⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hn y
    change H ((E 1).symm (E 1 x)) ((E (-1)).symm (E (-1) y)) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hH]
    congr 1
    funext k
    rw [hcov, hcov, he, he]
  · intro x hx
    let v := (E 1).symm x
    have hv : H v v = 0 := by
      have h := hx (E (-1) v)
      change H v ((E (-1)).symm (E (-1) v)) = 0 at h
      rwa [LinearEquiv.symm_apply_apply] at h
    have hv0 : v = 0 := by
      by_contra hn
      have h := hHpos v hn
      rw [hv, Complex.zero_re] at h
      exact (lt_irrefl 0) h
    exact (E 1).symm.injective (hv0.trans ((E 1).symm.map_zero).symm)
  · intro k x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hn y
    change H ((E 1).symm (ρ 1 k (E 1 x))) ((E (-1)).symm (ρ (-1) k (E (-1) y))) =
      H ((E 1).symm (E 1 x)) ((E (-1)).symm (E (-1) y))
    simpa only [hcov, LinearEquiv.symm_apply_apply] using hK k x y
  · intro Y x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hn y
    change H ((N.parameterTransportedAction hP Z χ E 1) (i Y) x) ((E (-1)).symm (E (-1) y)) +
      H ((E 1).symm (E 1 x)) ((N.parameterTransportedAction hP Z χ E (-1)) (i Y) y) = 0
    simpa only [LinearEquiv.symm_apply_apply, Complex.ofReal_one] using
      N.parameterTransportedAction_opposite_pairing hP Z hspan κ hκ χ E hE he ζ hζ hχ
        i a hi hreal b Λ H hH h₀ (1 : ℝ) Y x y

end Affine

end ClassicalFPP.OrdinaryInduction.NormalizedData
