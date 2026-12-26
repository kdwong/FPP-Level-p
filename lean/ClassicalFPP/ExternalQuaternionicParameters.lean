import ClassicalFPP.SectionFiveCartanData
import ClassicalFPP.SectionFiveLeviFactors
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveUnitaryIntervals
import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminantComparison

/-! The lowest-type and ordinary-induction correspondences used for Sp(p,q).
The statements below are propositions. They quantify over all parameters,
independently of any gap or choice of a moving set. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

/-- Transitivity for a singularization of a compact grading, retaining
the same Cartan representative. See Salamanca-Riba–Vogan, Proposition
2.12, Theorem 2.13 and Proposition 4.1(c). -/
def SingularizationStatement {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) : Prop :=
  ∀ {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
    {C : BottomLayerCartan D Q} {X : HarishChandraAction P V} (I : BottomLayerInput C X)
    (Z : CorrespondingLeviDatum C X I.weight I.lambdaA) (H : Q.C.h),
    (∃ T : P.kReal, (H : ℂ ⊗[ℝ] g) = Complex.I ⊗ₜ[ℝ] (T : g)) →
    (∀ a : Q.C.h.root, (a.1 H).im = 0) →
    (∀ a : Q.C.h.root, 0 ≤ (a.1 Q.grading).re → 0 ≤ (a.1 H).re) →
    nonnegativeRootSubalgebra Q.C.h H ≠ ⊤ →
    ∃ (B' : Type) (_ : CommRing B') (_ : HopfAlgebra ℂ B')
      (Q' : ProperThetaStableParabolic P B') (Z' : SelectedCohomologicalDatum Q' X)
      (e : Q'.C = Q.C), (e ▸ Q'.grading : Q.C.h) = H ∧
      (e ▸ (Z'.parameter + Q'.rhoU) : Module.Dual ℂ Q.C.h) = Z.parameter + Q.rhoU

/-- The fine parameter of an irreducible quaternionic symplectic module. -/
abbrev QuaternionicParameterRelation :=
  ∀ p q, GKModule.{0} (P[p,q]).pairCoordinates → CartanData → Prop

/-- A unitary fine parameter with the indicated common translation of
its compact coordinates. The split differential is unchanged. -/
abbrev SiegelParameterRelation :=
  ∀ p q, GKModule.{0} (originalQuaternionicSiegelPair p q) → CartanData → ℝ → Prop

/-- SR–V, Theorem 2.9 and Proposition 4.1(c). On the maximally split
Cartan the differential is (c,ν). The fine Levi Weyl group permutes
coordinates of equal compact weight. -/
def FineCharacterStatement (R : QuaternionicParameterRelation) : Prop :=
  ∀ {p q : ℕ} (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q) {V : Type} [AddCommGroup V] [Module ℂ V]
    {X : HarishChandraAction (P[p,q]) V},
    let C := quaternionicContentBottomLayerCartan α β ha hb i
    let Q := quaternionicContentProperParabolic α β ha hb i
    let c := quaternionicContentCoordinates α β
    let b := originalQuaternionicFullWeightBasis p q
    ∀ I : BottomLayerInput C X, I.lambdaA = originalQuaternionicContentWeight p q α β →
    ∀ Z : CorrespondingLeviDatum C X I.weight I.lambdaA,
    (∀ j, (b.repr (Z.parameter + Q.rhoU) j).im = 0) →
      ∃ f, R p q X.toGKModule f ∧ f.Rows c ∧
        ∃ (ν : Fin p ⊕ Fin q → ℝ) (σ : Equiv.Perm (Fin p ⊕ Fin q)),
          f.cartan = Finset.univ.val.map (fun j ↦ (c j, ν j)) ∧
          ∀ j, c (σ j) = c j ∧ (b.repr Z.parameter (σ j)).re =
            c j + ν j - (b.repr Q.rhoU (σ j)).re

/-- The product rule for the fine character on a coarser Levi, for
every initial set of positive compact parameters, including the full
set. SR–V, Proposition 2.12, Theorem 2.13 and Proposition 4.1, and
Gourevitch–Kemarsky, Theorem 1.1, with compact highest weights in
product coordinates. -/
def ZeroFactorStatement (R : QuaternionicParameterRelation) : Prop :=
  ∀ {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction (P[p,q]) V)
    (μ : CompactType K[p,q]) (ω : Module.Dual ℂ (originalQuaternionicCompactCartan p q))
    {f : CartanData} {c : Fin p ⊕ Fin q → ℝ}, X.IsIrreducible →
    (D[p,q]).IsLowest X.compactAction μ → (D[p,q]).IsHighestWeight μ ω →
    R p q X.toGKModule f → f.Rows c →
    (∀ i, 0 < c i) → Antitone (c ∘ Sum.inl) → Antitone (c ∘ Sum.inr) →
    ∀ (h23 : Theorem23Statement (P[p,q])) (S : Set ℝ), IsLowerSet S →
    ∀ {r t} (b : Bool) (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q), RowAxes b e →
    (∀ i, c i ∈ S ↔ i ∈ Set.range e) →
      ∃ J : GKModule.{0} (P[r,t]).pairCoordinates, J.IsIrreducible ∧
        R r t J ((f.restrict S).orient b) ∧ ZeroFactor X μ ω h23 e J

/-- SR–V, Proposition 4.2 and Theorem 4.3, for a compact residual
factor of trivial highest weight. The line parameter in Li–Paul–Tan–Zhu,
(2.6), (2.9), (2.11), is (k+1,2x). The irreducible module occurs as a
subquotient for some choice of chamber. -/
def OrdinaryCorrespondenceStatement (R : QuaternionicParameterRelation) : Prop :=
  ∀ {s m : ℕ} {J : GKModule.{0} (P[s + m,s]).pairCoordinates} {f},
    R (s + m) s J f → f.lower = 0 →
    f.upper = Finset.univ.val.map (fun i : Fin m ↦ (i.val : ℝ) + 1) →
    ∀ (k : Fin s → ℕ) (x : Fin s → ℝ), (∀ i, 0 ≤ x i) →
      f.pairs = Finset.univ.val.map (fun i ↦ (((k i : ℝ) + 1) / 2, x i)) →
      ∃ a : QuaternionicOrdinaryChamber s,
        GKModule.IsSubquotient J (quaternionicChamberStandardModule s m k x a)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

/-- Restriction to the Siegel Levi subtracts half its radical determinant.
SR–V, Proposition 2.12, Theorem 2.13 and Proposition 4.1(c). -/
def SiegelRestrictionStatement (R : QuaternionicParameterRelation)
    (U : SiegelParameterRelation) : Prop :=
  ∀ {p q} (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q) {V : Type} [AddCommGroup V] [Module ℂ V]
    {X : HarishChandraAction (P[p,q]) V} {f}, R p q X.toGKModule f →
    let C := quaternionicSiegelBottomLayerCartan α β ha hb i
    let Q := quaternionicSiegelProperParabolic p q α β ha hb i
    ∀ I : BottomLayerInput C X, I.lambdaA = originalQuaternionicContentWeight p q α β →
    ∀ (Z : CorrespondingLeviDatum C X I.weight I.lambdaA) (n : ℕ),
    parabolicCharacterWeight C Q.determinantPairCharacter =
      originalQuaternionicCoordinateWeight p q (fun _ ↦ (n : ℂ)) →
    U p q (quaternionicSiegelUnitaryModule p q α β ha hb i Z.inducing) f (-(n : ℝ) / 2)

/-- The pairs and the unmatched coordinates of Wong, Definition 4.7.
The common translation t acts only on the compact parameter. -/
def CartanData.Describes {p q} (f : CartanData) (t : ℝ) (d : UnitaryBlockDatum p q) : Prop :=
  (∀ z, z ∈ f.pairs ↔ ∃ k, ∃ l : d.Pairs k,
    (d.block k).content = z.1 + t ∧ (d.block k).exponent l = z.2) ∧
  ∀ k, (d.block k).topSize ≠ (d.block k).bottomSize →
    (d.block k).content - t ∈ f.upper + f.lower

/-- Determinant translation and the prescribed lowest-type classification
of all real Hermitian unitary modules. See Wong, Theorem 2.1, Proposition
4.5 and Definition 4.7. The interval and duality inputs are those of
Section 3. The lowest-type predicate is written on the Levi itself. -/
structure UnitaryParameterStatement (U : SiegelParameterRelation) : Prop where
  twist : ∀ {p q} {Y Y' : GKModule.{0} (originalQuaternionicSiegelPair p q)}
    {f t} (n : ℕ), U p q Y f t →
    (Y' ≅ pairCharacterTwist (quaternionicSiegelDeterminantCharacter p q n) Y) →
    U p q Y' f (t + n)
  classify : ∀ {p q} (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    let C := quaternionicSiegelBottomLayerCartan α β ha hb i
    let Q := quaternionicSiegelProperParabolic p q α β ha hb i
    ∀ (Z : GKModule.{0} Q.leviPair) {f t},
    let Y := quaternionicSiegelUnitaryModule p q α β ha hb i Z
    let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
    U p q Y f t → Y.IsIrreducible →
    (∃ b : Y.InvariantHermitianForm γ, b.toForm.Nondegenerate) →
    ∀ (ν : UnitaryWeight p q), (∃ τ, C.IsLeviLowest Z τ (quaternionicUnitaryCoordinateWeight p q ν)) →
      ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
        (M : UnitaryMatrixCoordinates F), F.conjugation = γ ∧ M.IsStandard ∧
        (∀ w hw, (compactUnitaryFactorCoordinates p q).HasHighestWeight (F.compactType w hw) w) ∧
        F.UnitaryInputs ∧ F.ChainIntervals ∧
        ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ d.lowestWeight = ν ∧ f.Describes t d ∧
          Nonempty (F.representation d ≅ Y)

end ClassicalFPP.SectionFive
