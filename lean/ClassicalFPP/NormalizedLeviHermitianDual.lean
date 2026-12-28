import ClassicalFPP.DeterminantUnitaryTwist
import ClassicalFPP.RationalHermitianForm
import Mathlib.RingTheory.HopfAlgebra.GroupLike

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (hB : AlgebraicPointsSeparate B)

open Representations

local notation "γ" => Q.leviPairConjugation hP
local notation "D" => fun Z ↦ restrictedHermitianDual Z γ hB Q.levi_preservesBracket
local notation "ev" => fun Z ↦ restrictedHermitianEvaluation Z γ hB Q.levi_preservesBracket
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "δ" => Q.compactLeviCoordinateConjugation hP
local notation "d" => Q.determinantCharacter

private theorem atPoint_shift {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p : B →ₐ[ℂ] ℂ) (c : B) (x : E ⊗[ℂ] B) :
    LinearMap.tensorComponent p.toLinearMap (shift E c x) =
      p c • LinearMap.tensorComponent p.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v a => simp [shift, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul, smul_smul]

private theorem determinantCharacter_conjugate_inv (p : Points) :
    conj (((δ).point p⁻¹).ofConv d) = p.ofConv d := by
  have hp : (p⁻¹).ofConv d * p.ofConv d = 1 := by
    change p.ofConv (HopfAlgebra.antipode ℂ d) * p.ofConv d = 1
    rw [← map_mul, Q.determinantCharacter_groupLike.antipode_mul_cancel, map_one]
  calc
    _ = conj (((δ).point p⁻¹).ofConv d) * ((p⁻¹).ofConv d * p.ofConv d) := by rw [hp, mul_one]
    _ = _ := by rw [← mul_assoc, Q.determinantCharacter_conjugate_mul hP p⁻¹, one_mul]

set_option maxHeartbeats 480000 in
private theorem untwistHermitianFunctional (Z : Representations.{u} Q.leviPair) :
    let V := Q.normalizedLevi Z
    ∀ f : (D V).V, ∃ g : (D Z).V, ∀ v : Z.V, ev Z g v = ev V f v := by
  intro V
  let c : GroupLike ℂ B := ⟨d, Q.determinantCharacter_groupLike⟩
  let d' : TauCeti.Comodule ℂ B (D V).V :=
    let _ := (D V).coaction
    twist c⁻¹
  have hPoints (p : Points) (f : (D V).V) (v : Z.V) :
      ev V (atPoint p.ofConv d' f) v = ev V f (atPoint ((δ).point p⁻¹).ofConv Z.coaction v) := by
    have ht : atPoint p.ofConv d' f =
        p.ofConv (↑(c⁻¹) : B) • atPoint p.ofConv (D V).coaction f :=
      atPoint_shift p.ofConv (↑(c⁻¹) : B) ((D V).coact f)
    let q := ((δ).point p⁻¹).ofConv
    let v₀ : V.V := v
    have hv : ev V f (atPoint q V.coaction v₀) =
        p.ofConv d • ev V f (atPoint q Z.coaction v) := by
      let y : V.V := atPoint q Z.coaction v
      have he : ev V f (atPoint q V.coaction v₀) = ev V f (q d • y) :=
        congrArg (ev V f) (Q.normalizedLevi_atPoint_action Z q v)
      have hs := (ev V f).map_smulₛₗ (q d) y
      exact he.trans (hs.trans (congrArg (· • ev V f y) (Q.determinantCharacter_conjugate_inv hP p)))
    have hp : p.ofConv (↑(c⁻¹) : B) * p.ofConv d = 1 := by
      change p.ofConv (HopfAlgebra.antipode ℂ d) * p.ofConv d = 1
      rw [← map_mul, Q.determinantCharacter_groupLike.antipode_mul_cancel, map_one]
    calc
      _ = ev V (p.ofConv (↑(c⁻¹) : B) • atPoint p.ofConv (D V).coaction f) v₀ :=
        congrArg (fun y : (D V).V ↦ ev V y v₀) ht
      _ = p.ofConv (↑(c⁻¹) : B) • ev V (atPoint p.ofConv (D V).coaction f) v₀ :=
        LinearMap.congr_fun ((ev V).map_smul _ _) v₀
      _ = p.ofConv (↑(c⁻¹) : B) • ev V f (atPoint q V.coaction v₀) :=
        congrArg (p.ofConv (↑(c⁻¹) : B) • ·)
          (restrictedHermitianDual_atPoint V γ hB Q.levi_preservesBracket p f v₀)
      _ = _ := by rw [hv, smul_smul, hp, one_smul]
  let G : (D V).V →ₗ[ℂ] (D Z).V := by
    let _ := d'
    let _ := (D Z).coaction
    exact (restrictedHermitianLift Z γ hB d' Q.levi_preservesBracket (ev V) hPoints).toLinearMap
  have hG (f : (D V).V) (v : Z.V) : ev Z (G f) v = ev V f v := by
    let _ := d'
    let _ := (D Z).coaction
    exact restrictedHermitianLift_evaluation Z γ hB d' Q.levi_preservesBracket (ev V) hPoints f v
  exact fun f ↦ ⟨G f, hG f⟩

private theorem twistHermitianEvaluation (Z : Representations.{u} Q.leviPair)
    (x : Q.l) (f₀ : (D Z).V) (v₀ : Z.V) :
    ev Z (Q.leviDeterminantTwist (D Z).action x f₀) v₀ =
      -ev Z f₀ (Q.leviDeterminantTwist Z.action (Q.leviConjugation x) v₀) := by
  have hconj : Q.determinantTrace (Q.leviConjugation x) = -conj (Q.determinantTrace x) :=
    Q.trace_radicalAction_levi_conjugation x
  have hact : ev Z ((D Z).action x f₀) v₀ =
      -ev Z f₀ (Z.action (Q.leviConjugation x) v₀) :=
    restrictedHermitianDual_action_apply Z γ hB Q.levi_preservesBracket x f₀ v₀
  rw [Q.leviDeterminantTwist_apply, Q.leviDeterminantTwist_apply]
  change ev Z ((D Z).action x f₀ + Q.determinantTrace x • f₀) v₀ =
    -ev Z f₀ (Z.action (Q.leviConjugation x) v₀ + Q.determinantTrace (Q.leviConjugation x) • v₀)
  rw [hconj]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    hact, map_neg, Complex.conj_conj, neg_smul, neg_add_rev, neg_neg]
  abel

/-- Suppose two injective maps into the Hermitian dual intertwine the Lie
algebra actions and have the same image. A compact intertwiner that identifies
these maps is an isomorphism of Harish–Chandra pair modules. -/
private def hermitianIsoOfLift (V T U : Representations.{u} Q.leviPair)
    (E : T.V →ₗ[ℂ] FullHermitianDual V.V) (J₀ : U.V →ₗ[ℂ] FullHermitianDual V.V)
    (a : T.V →ₗ[ℂ] U.V)
    (hK : a.rTensor B ∘ₗ T.coact = U.coact ∘ₗ a)
    (ha : ∀ (f : T.V) (v : V.V), J₀ (a f) v = E f v)
    (hL : ∀ (x : Q.l) (f : T.V) (v : V.V),
      E (T.action x f) v = -E f (V.action (Q.leviConjugation x) v))
    (hU : ∀ (x : Q.l) (f : U.V) (v : V.V),
      J₀ (U.action x f) v = -J₀ f (V.action (Q.leviConjugation x) v))
    (hinj : Function.Injective E) (hJ : Function.Injective J₀)
    (hsur : ∀ f : U.V, ∃ g : T.V, ∀ v : V.V, E g v = J₀ f v) :
    {e : T ≅ U // ∀ f v, J₀ (linearMap e.hom f) v = E f v} := by
  have hLie (x : Q.l) (f : T.V) : a (T.action x f) = U.action x (a f) := by
    apply hJ
    apply LinearMap.ext
    intro v
    exact (ha _ _).trans ((hL x f v).trans ((congrArg Neg.neg
      (ha f (V.action (Q.leviConjugation x) v)).symm).trans
      (hU x (a f) v).symm))
  have hb : Function.Bijective a := by
    constructor
    · intro f g he
      apply hinj
      exact LinearMap.ext fun v ↦ (ha f v).symm.trans
        ((congrArg (fun z : U.V ↦ J₀ z v) he).trans (ha g v))
    · intro f
      obtain ⟨g, hg⟩ := hsur f
      exact ⟨g, hJ
        (LinearMap.ext fun v ↦ (ha g v).trans (hg v))⟩
  let u : T ⟶ U := ofMap a ⟨hLie, hK.symm⟩
  exact ⟨isoOfBijective u hb, ha⟩

set_option maxHeartbeats 540000 in
private def hermitianIsoOfEvaluation (V T : Representations.{u} Q.leviPair)
    (E : T.V →ₗ[ℂ] FullHermitianDual V.V)
    (hT : ∀ (p : Points) (f : T.V) (v : V.V),
      E (atPoint p.ofConv T.coaction f) v =
        E f (atPoint ((δ).point p⁻¹).ofConv V.coaction v))
    (hL : ∀ (x : Q.l) (f : T.V) (v : V.V),
      E (T.action x f) v = -E f (V.action (Q.leviConjugation x) v))
    (hinj : Function.Injective E)
    (hsur : ∀ f : (D V).V, ∃ g : T.V, ∀ v : V.V, E g v = ev V f v) :
    {e : T ≅ D V // ∀ f v, ev V (linearMap e.hom f) v = E f v} := by
  let _ := T.coaction
  let _ := (D V).coaction
  let F := restrictedHermitianLift V γ hB T.coaction Q.levi_preservesBracket E hT
  exact Q.hermitianIsoOfLift V T (D V) E (ev V) F.toLinearMap F.map_coact
    (restrictedHermitianLift_evaluation V γ hB T.coaction Q.levi_preservesBracket E hT)
    hL (restrictedHermitianDual_action_apply V γ hB Q.levi_preservesBracket)
    hinj (restrictedHermitianEvaluation_injective V γ hB Q.levi_preservesBracket) hsur

set_option maxHeartbeats 950000 in
private def normalizedLeviHermitianDualIsoData (Z : Representations.{u} Q.leviPair) :
    {e : Q.normalizedLevi (D Z) ≅ D (Q.normalizedLevi Z) //
      ∀ (f : (Q.normalizedLevi (D Z)).V) (v : Z.V),
        ev (Q.normalizedLevi Z) (linearMap e.hom f) v = ev Z f v} := by
  let V := Q.normalizedLevi Z
  let T := Q.normalizedLevi (D Z)
  have hT (p : Points) (f : T.V) (v : V.V) :
      ev Z (atPoint p.ofConv T.coaction f) v =
        ev Z f (atPoint ((δ).point p⁻¹).ofConv V.coaction v) := by
    let f₀ : (D Z).V := f
    let v₀ : Z.V := v
    let q := ((δ).point p⁻¹).ofConv
    have hv : ev Z f₀ (q d • atPoint q Z.coaction v₀) =
        p.ofConv d • ev Z f₀ (atPoint q Z.coaction v₀) := by
      rw [map_smulₛₗ, Q.determinantCharacter_conjugate_inv hP p]
    calc
      _ = ev Z (p.ofConv d • atPoint p.ofConv (D Z).coaction f₀) v₀ :=
        congrArg (fun y : (D Z).V ↦ ev Z y v₀) (Q.normalizedLevi_atPoint_action (D Z) p.ofConv f₀)
      _ = p.ofConv d • ev Z (atPoint p.ofConv (D Z).coaction f₀) v₀ :=
        LinearMap.congr_fun ((ev Z).map_smul _ _) v₀
      _ = p.ofConv d • ev Z f₀ (atPoint q Z.coaction v₀) :=
        congrArg (p.ofConv d • ·)
          (restrictedHermitianDual_atPoint Z γ hB Q.levi_preservesBracket p f₀ v₀)
      _ = ev Z f₀ (q d • atPoint q Z.coaction v₀) := hv.symm
      _ = _ := congrArg (ev Z f₀) (Q.normalizedLevi_atPoint_action Z q v₀).symm
  exact Q.hermitianIsoOfEvaluation hP hB V T (ev Z) hT
    (Q.twistHermitianEvaluation hP hB Z)
    (restrictedHermitianEvaluation_injective Z γ hB Q.levi_preservesBracket)
    (Q.untwistHermitianFunctional hP hB Z)

/-- The rational Hermitian dual of the determinant-twisted Levi module is
the determinant twist of its rational Hermitian dual. -/
def normalizedLeviHermitianDualIso (Z : Representations.{u} Q.leviPair) :
    Q.normalizedLevi (D Z) ≅ D (Q.normalizedLevi Z) :=
  (Q.normalizedLeviHermitianDualIsoData hP hB Z).val

theorem normalizedLeviHermitianDualIso_evaluation (Z : Representations.{u} Q.leviPair)
    (f : (Q.normalizedLevi (D Z)).V) (v : Z.V) :
    ev (Q.normalizedLevi Z) (linearMap (Q.normalizedLeviHermitianDualIso hP hB Z).hom f) v =
      ev Z f v :=
  (Q.normalizedLeviHermitianDualIsoData hP hB Z).property f v

end ClassicalFPP.ProperThetaStableParabolic
