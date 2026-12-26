import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.CompactRealPoints
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData

/-! Cited normalized Knapp--Stein theory for the original quaternionic modules.

External reference: Knapp--Stein, Intertwining Operators for Semisimple
Groups II, Theorem6.6, Proposition7.5, Lemmas8.1 and8.3, Theorem8.4,
and Proposition8.5(v) at zero parameter. The finite inducing coefficients
are the original symmetric quaternionic line coefficients with their
compensating reduced-norm parameters. The forward normalization is chosen
regular in the positive direction; regularity at zero is the unitary
regularity in Proposition8.5(v).
The opposite-parameter pairing is the standard compact L2 pairing for
normalized ordinary induction, in the compact realization of Section1,
equation(1.6), printed page15. It is a statement for arbitrary real
parameters and finite inducing degrees, independent of a detecting type
or a deformation. No Hermitian form on a selected quotient is admitted.
Reference: https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf

The finite decomposition at zero uses Knapp--Stein II, Theorem13.4.
The positive-image assertion is the Langlands classification and retention
of lowest compact types: Adams--van Leeuwen--Trapa--Vogan, Theorem6.1 and
Proposition6.6(2). It is asserted on each irreducible tempered summand,
after an evaluation-preserving identification with the actual induction
in stages, rather than on the unselected fine induction.
Reference: https://math.mit.edu/~dav/hermitianFormsSMFrefC.pdf

Associated-parabolic reordering also supplies the common compact
representation and equality of the sets of irreducible subquotients.
These are the standard compact realization and Weyl-invariance of
normalized induced characters; they are additional general-theory input,
not consequences of an abstract regular cocycle alone.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry ClassicalFPP.RationalComodule
open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient quaternionicResidualOrdinaryStandardModule

/-- Ordinary opposite-parameter duality on specified algebraic joint modules. -/
structure OrdinaryKnappSteinOppositePairing {A g₀ K : Type}
    [CommRing A] [HopfAlgebra ℂ A] [LieRing g₀] [LieAlgebra ℝ g₀] [Group K]
    (P : PairCoordinates A (ℂ ⊗[ℝ] g₀))
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (X Y : GKModule.{0} P) where
  compactEquiv : Representation.Equiv
    ((pointRepresentation X.coaction).comp κ) ((pointRepresentation Y.coaction).comp κ)
  mixed : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ
  separating : mixed.SeparatingLeft
  compact_invariant : ∀ k v w,
    mixed (((pointRepresentation Y.coaction).comp κ) k v)
      (((pointRepresentation X.coaction).comp κ) k w) = mixed v w
  real_invariant : ∀ (Z : g₀) v w,
    mixed (Y.action ((1 : ℂ) ⊗ₜ[ℝ] Z) v) w + mixed v (X.action ((1 : ℂ) ⊗ₜ[ℝ] Z) w) = 0
  reference : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ
  reference_symmetric : reference.IsSymm
  reference_positive : ∀ v, v ≠ 0 → 0 < (reference v v).re
  reference_invariant : ∀ k v w,
    reference (((pointRepresentation X.coaction).comp κ) k v)
      (((pointRepresentation X.coaction).comp κ) k w) = reference v w
  normalization : ∀ v w, mixed (compactEquiv v) w = reference v w

/-- Relative inducing data between two specified Levi subalgebras, with
the original inclusions, projections and compact-coordinate identity. -/
structure OrdinaryKnappSteinCoarseStage {A B C g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    (P : PairCoordinates A g) (coarse fine : LieSubalgebra ℂ g)
    (Kc : PairCoordinates B coarse) (Kf : PairCoordinates C fine)
    (Nc : OrdinaryInduction.NormalizedData P Kc)
    (Nf : OrdinaryInduction.NormalizedData P Kf) where
  inner : OrdinaryInduction.NormalizedData (A := B) (B := C)
    (g := coarse) (l := fine) Kc Kf
  coarse_bracket : EnvelopingCoaction.PreservesBracket Kc.adjoint
  fineInclusion : Nf.parabolicData.parabolic →ₗ⁅ℂ⁆ Nc.parabolicData.parabolic
  fineInclusion_val : ∀ X, (fineInclusion X).val = X.val
  inner_parabolic : inner.parabolicData.parabolic = Nf.parabolicData.parabolic.comap coarse.incl
  inner_projection : ∀ X : inner.parabolicData.parabolic,
    (inner.parabolicData.projection X).val =
      (Nf.parabolicData.projection ⟨X.val.val, by
        change X.val ∈ Nf.parabolicData.parabolic.comap coarse.incl
        rw [← inner_parabolic]
        exact X.property⟩).val
  compact_square : ∀ z : A,
    inner.parabolicData.compact.coordinate (Nc.parabolicData.compact.coordinate z) =
      Nf.parabolicData.compact.coordinate z
  zeroCharacter : PairCharacter inner.parabolicData.parabolicPair
  zeroCharacter_value : zeroCharacter.value = 1
  zeroCharacter_differential : ∀ X, zeroCharacter.differential X = 0

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance chamberFibreAddGroup (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation "Std" lam:max x:max => quaternionicResidualOrdinaryStandardModule s m lam x
local notation "L[" c "]" => quaternionicResidualOrdinaryLevi s m c
local notation "Lp[" c "]" => quaternionicResidualOrdinaryLeviPair s m c
local notation "N[" c "]" => quaternionicResidualOrdinaryNormalizedData s m c
local notation "d₀" => quaternionicResidualRegularParameters s
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s

/-- The chamber with all split signs reversed. -/
def quaternionicOppositeChamber (a : QuaternionicOrdinaryChamber s) :
    QuaternionicOrdinaryChamber s := (a.1, fun i ↦ -a.2 i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An actual relative ordinary datum inside the coarse Levi. Existence
of this datum, the indicated inclusions and the induction-in-stages
identification are application constructions; they are not admitted by
the general theorem below. -/
abbrev QuaternionicOrdinaryCoarseStage (c : Fin s → ℝ) :=
  OrdinaryKnappSteinCoarseStage
    (A := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
    (B := quaternionicResidualOrdinaryCompactCoordinates s m c)
    (C := quaternionicResidualOrdinaryCompactCoordinates s m d₀)
    (g := ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε)
    («P» := (P).pairCoordinates) (coarse := L[c]) (fine := L[d₀])
    (Kc := Lp[c]) (Kf := Lp[d₀]) (Nc := N[c]) (Nf := N[d₀])

/-- The actual zero-parameter induction in the coarse Levi, with the
compensated finite quaternionic coefficient. -/
def quaternionicCoarseZeroInduction (c : Fin s → ℝ)
    (stage : QuaternionicOrdinaryCoarseStage s m c) (lam : Fin s → ℕ) :
    GKModule.{0} Lp[c] :=
  (stage.inner.parameterFunctor stage.zeroCharacter stage.coarse_bracket).obj
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0)

/-- The standard duality of normalized induction at opposite real
parameters. This is a pairing between the original ordinary modules,
not a form on an irreducible constituent. -/
abbrev QuaternionicOrdinaryOppositePairing (lam : Fin s → ℕ) (x : Fin s → ℝ) :=
  OrdinaryKnappSteinOppositePairing
    (A := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
    (g₀ := quaternionicSymplecticRealLie ε) (P).pairCoordinates κ (Std lam x) (Std lam (-x))

/-- The two cited general image assertions, on the same family of
operators. The finite decomposition occurs only in the actual coarse
Levi at zero. The positive image assertion is conditional on a genuine
stages isomorphism preserving the original inducing evaluation. -/
def QuaternionicPositiveLanglandsInput {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ)
    (F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x)) : Prop :=
  ∀ v a,
    let c := quaternionicChamberExponents a (x v)
    let degrees := quaternionicChamberDegrees a lam
    (∀ i, 0 ≤ c i) → Monotone c →
    ∀ stage : QuaternionicOrdinaryCoarseStage s m c,
      let Z := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
      let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
      (∃ (k : ℕ) (U : Fin k → GKModule.{0} Lp[c]) (b : Bicone U),
        Nonempty b.IsBilimit ∧ (∀ i, (U i).IsIrreducible) ∧ Nonempty (U₀ ≅ b.pt)) ∧
      ∀ χ : PairCharacter (N[c]).parabolicData.parabolicPair,
        χ.value = 1 →
        (∀ X : (N[d₀]).parabolicData.parabolic,
          χ.differential (stage.fineInclusion X) =
            (quaternionicResidualOrdinaryStandardParameters s m (0 : Fin s → ℕ) c).differential X) →
        let O := (N[c]).parameterFunctor χ (P).preservesBracket
        ∀ e : quaternionicChamberStandardFamily s m lam x v a ≅ O.obj U₀,
          (quaternionicChamberFibreCoordinates s m lam a).toLinearMap.comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z).comp
                (((N[c]).parameterEvaluation (P).preservesBracket χ U₀).comp
                  (GKModule.linearMap e.hom))) = quaternionicChamberEvaluation s m lam (x v) a →
          ∀ hlong : F.regular v a (quaternionicOppositeChamber s a),
            ∀ {k : ℕ} {U : Fin k → GKModule.{0} Lp[c]}
              (b : Bicone U), b.IsBilimit → (∀ i, (U i).IsIrreducible) →
              ∀ (eT : U₀ ≅ b.pt) (i : Fin k),
                SectionThree.PositiveLanglandsImage
                  (originalQuaternionicCompactWeightData (s + m) s)
                  (O.map (b.ι i ≫ eT.inv) ≫ e.inv ≫
                    F.operator v a (quaternionicOppositeChamber s a) hlong)

/-- The general associated-parabolic reordering assertions. The first
comparison is compact-equivariant and is not asserted to intertwine the
Lie actions. The second concerns irreducible subquotients, not a quotient
map from one entire induction to another. -/
def QuaternionicAssociatedOrdinaryInput {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ) : Prop :=
  (∀ v a b,
    let X := quaternionicChamberStandardFamily s m lam x v a
    let Y := quaternionicChamberStandardFamily s m lam x v b
    letI := X.coaction
    letI := Y.coaction
    ∃ j : TauCeti.Comodule.Hom ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) X.V Y.V,
      Function.Bijective j) ∧
  (∀ v a b (Y : GKModule.{0} (P).pairCoordinates), Y.IsIrreducible →
    (GKModule.IsSubquotient Y (quaternionicChamberStandardFamily s m lam x v a) ↔
      GKModule.IsSubquotient Y (quaternionicChamberStandardFamily s m lam x v b)))

/-- Rank-one restriction in Knapp--Stein II, Proposition 7.5, expressed
on the actual coefficient images. An adjacent normalized operator
preserves the kernel of restriction to the corresponding original
rank-one subgroup. This asserts neither a local transition constant nor
injectivity on a compact type. -/
def QuaternionicKnappSteinRankOneLocality {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ)
    (F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x)) : Prop :=
  (∀ v a (e : Fin 2 ↪ Fin s), (e 0).val = (e 1).val + 1 →
    ∀ h : F.regular v a (quaternionicExchangeChamber s e a),
      (quaternionicChamberCoefficientRestriction s m lam x v a
        (exchangeAmbientLieHom s m e)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam x v
        (quaternionicExchangeChamber s e a) (exchangeAmbientLieHom s m e)).comp
          (GKModule.linearMap (F.operator v a (quaternionicExchangeChamber s e a) h))).ker) ∧
  (∀ (hs : 0 < s) v a (h : F.regular v a (quaternionicFirstEndChamber s a)),
      (quaternionicChamberCoefficientRestriction s m lam x v a
        (quaternionicFirstEndInclusion s m hs)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam x v
        (quaternionicFirstEndChamber s a) (quaternionicFirstEndInclusion s m hs)).comp
          (GKModule.linearMap (F.operator v a (quaternionicFirstEndChamber s a) h))).ker)

/-- The cited general normalized Knapp--Stein theorem on the actual
ordinary modules. The regular cocycle, forward regularity, and dependence
on crossed-root parameters are recorded separately. Rank-one transition
constants and detecting-space injectivity are application results. -/
axiom quaternionicOrdinary_normalized_knappStein_family
    {Λ : Type*} (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ) :
    ∃ F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x),
      (∀ v a b c, F.regular v a b → F.regular v b c → F.regular v a c) ∧
      (∀ v a b,
        (∀ p q : Fin s ⊕ Fin s,
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q →
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p →
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v) p ≤
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v) q) →
        F.regular v a b) ∧
      F.CompactInvariantOfCrossedParameters
        (fun a ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a))
        (fun v ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) (x v))
        (fun v a ↦ quaternionicChamberEvaluation s m lam (x v) a) ∧
      (∀ v a, Nonempty (QuaternionicOrdinaryOppositePairing s m
        (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (x v)))) ∧
      QuaternionicPositiveLanglandsInput s m lam x F ∧
      QuaternionicAssociatedOrdinaryInput s m lam x ∧
      QuaternionicKnappSteinRankOneLocality s m lam x F

end ClassicalFPP.SectionFive
