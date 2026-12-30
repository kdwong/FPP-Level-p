import ClassicalFPP.SplitCorootChambers
import ClassicalFPP.SplitAssociatedSeries
import ClassicalFPP.SplitFlagPlaneNormalization
import ClassicalFPP.SplitLongRestriction
import ClassicalFPP.SplitOperatorComparisons

/-! The normalized standard integral in split symplectic coordinates,
on the region of regularity obtained by rank-one factorization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

open AlgebraicKnappSteinFamily

variable {I V : Type} {b : Fin n → ℝ} {F : SplitFibre b}
    {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ}
    (D : SplitFlagSeries F grade u)

local notation "g₀" => (fun a ↦ w (grade a))
local notation "λ₀" => (fun v ↦ w (u v))


/-- Discreteness modulo the split centre is invariant under an
identification of full Levis. The identification includes the action
of the entire compact Levi, as well as the infinitesimal action. -/
inductive SplitFibre.Discrete : ∀ {d : Fin n → ℝ}, SplitFibre d → Prop
  | direct {d : Fin n → ℝ} {C : SplitFibre d}
      (h : DiscreteSplitFibre d C.pair C.compact C.projection C.module) : Discrete C
  | transport {x d : Fin n → ℝ} {Z : Representations.{0} (L x)} {U : Representations.{0} (L d)}
      (h : DiscreteSplitFibre x (L x) (res x) LieHom.id Z)
      (j : U.V ≃ₗ[ℂ] Z.V)
      (hj : (fullLeviFibre x Z).Identifies (fullLeviFibre d U) j) :
      Discrete (fullLeviFibre d U)

namespace SplitFlagSeries

/-- Restriction of the normalized integral to a common Levi. The
identity is at outer evaluation. The relative operator is normalized
in the compact realization of the smaller group. -/
def Restricts (v : V) (a t : I) (A : D.standard v a ⟶ D.standard v t) : Prop :=
  ∀ (c : Fin n → ℝ) (R : SplitStage (D.coeff a) c) (S : SplitStage (D.coeff t) c)
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair),
    N.parabolicData.parabolic = par c →
    N.parabolicData.compact.coordinate = res c →
    (∀ X : N.parabolicData.parabolic, ∀ Y : par c, X.val = Y.val →
      N.parabolicData.projection X = lemma47OriginalSplitLeviProjection n c Y) →
    (χ.value : B c) = 1 →
    let G := N.parameterFunctor χ (P₀).preservesBracket
    ∀ (e : D.standard v a ≅ G.obj R.standard) (e' : D.standard v t ≅ G.obj S.standard),
      EvaluatesInStages R (D.evaluation v a) N χ e →
      EvaluatesInStages S (D.evaluation v t) N χ e' →
      ∃ T : R.standard ⟶ S.standard,
        (N.parameterEvaluation (P₀).preservesBracket χ S.standard).comp
            (Representations.linearMap (A ≫ e'.hom)) =
          (Representations.linearMap T).comp
            ((N.parameterEvaluation (P₀).preservesBracket χ R.standard).comp (Representations.linearMap e.hom)) ∧
        NormalizedOnCircle R S (D.fibre a) (D.fibre t) T ∧
        NormalizedOnThreeSpace R S (D.fibre a) (D.fibre t) T

/-- In a closed chamber, factor first through the zero Levi and then
through the strictly positive integral. -/
def RestrictsToOpposite (v : V) (a t : I) (A : D.standard v a ⟶ D.standard v t) : Prop :=
  (∀ i j, w (grade t) i < w (grade t) j ↔ w (grade a) j < w (grade a) i) →
  ∀ (c : Fin n → ℝ) (R : SplitStage (D.coeff a) c),
    (∀ i j, w c i < w c j ↔ w (u v) i < w (u v) j) →
    (∀ X, R.twist.differential X = 0) →
    ∀ (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair),
      SplitOuter c c (u v) N χ →
      ∀ (e : D.standard v a ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard),
        EvaluatesInStages R (D.evaluation v a) N χ e →
        LongRestriction R N χ (u v) (e.inv ≫ A)

/-- The real regular values of the normalized operators. All identities
are specified on evaluations in a fixed inducing space. The parameter
condition concerns the coroots of the ambient symplectic group. -/
structure NormalizedValues where
  value : ∀ v a t, PositiveCoroots (grade a) (grade t) (u v) →
    (D.standard v a ⟶ D.standard v t)
  identity : ∀ v a h x, D.commonEvaluation v a (Representations.linearMap (value v a a h) x) =
    D.commonEvaluation v a x
  composition : ∀ v a t z h₁ h₂ h₃ x,
    D.commonEvaluation v z (Representations.linearMap (value v a z h₃) x) =
      D.commonEvaluation v z (Representations.linearMap (value v t z h₂)
        (Representations.linearMap (value v a t h₁) x))
  compact : ∀ v v' a t h h',
    (∀ i j, w (grade a) i < w (grade a) j → w (grade t) j < w (grade t) i →
      realSplitCorootValue (u v) i j = realSplitCorootValue (u v') i j) →
    letI := (D.standard v a).coaction
    letI := (D.standard v' a).coaction
    ∀ (i : TauCeti.Comodule.Hom ℂ A₀ (D.standard v a).V (D.standard v' a).V),
      (∀ x, D.commonEvaluation v' a (i x) = D.commonEvaluation v a x) →
      ∀ x, D.commonEvaluation v' t (Representations.linearMap (value v' a t h') (i x)) =
        D.commonEvaluation v t (Representations.linearMap (value v a t h) x)
  restriction : ∀ v a t h, D.Restricts v a t (value v a t h)
  opposite : ∀ v a t h, D.RestrictsToOpposite v a t (value v a t h)

/-- The classical normalized standard operator theorem, in the
compact realization, for discrete series modulo the split centre.

* Knapp--Stein II, Thm. 6.6, Prop. 7.1 and Prop. 7.5, gives the
  standard intertwining integral and the adjacent restriction. The
  normalizing factors are those of the rank-one Levi (Lemma 8.3 and
  Thm. 8.4). Prop. 8.5 gives equivalence of realizations and the
  unitary specialization, including the origin.
* For a strictly positive crossing use Harish-Chandra's convergence
  theorem for tempered coefficients (Wan, Prop. 2.6.1). Arthur,
  Intertwining operators and residues I, Thm. 2.1 (R2), (R3), (R7),
  gives composition, restriction in stages and a scalar factor with
  neither zero nor pole on this open cone. At a zero crossing use
  Knapp--Stein II, Prop. 8.5(ii,v). Only the crossed coroots enter.
  Multiplying the rank-one operators by reciprocal scalars for the
  two orientations preserves the composition law. We specify the
  scalars in the following compact convention.
* We use the normalization at the identity, before a Weyl
  identification. For a real root the two fine odd weights have the
  same scalar (AVTV, proof of Prop. 10.7(5), pp. 62--63). On the
  three-dimensional block normalize on the lowest compact type
  (AVTV, Prop. 14.2). In the restriction from SO(3) to SO(2) the
  weights of degree j are -j through j. The discrete plane starts
  at absolute degree at least two. Thus among representations with
  all these degrees at most two, only the degree-two lowest type
  can contribute, and only if the plane itself starts at two.
* The opposite restriction is the product formula with the unitary
  comparison on the zero Levi. The positive integral acts on the
  values of the inducing functions and hence restricts naturally to
  every summand. No simplicity of its full image is asserted.

https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf
https://www.claymath.org/library/cw/arthur/pdf/28.pdf
https://sites.rutgers.edu/chen-wan/wp-content/uploads/sites/518/2020/08/Thesis.pdf#page=30
https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf -/
def NormalizedStandardIntegralsStatement : Prop :=
  ∀ {n : ℕ} {I V : Type} {b : Fin n → ℝ} {F : SplitFibre b}
    {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ} (D : SplitFlagSeries F grade u)
    (closed : Function.Surjective F.compact)
    (h : ∀ a, (D.coeff a).Discrete),
    Nonempty D.NormalizedValues

end SplitFlagSeries
end ClassicalFPP.SectionFour
