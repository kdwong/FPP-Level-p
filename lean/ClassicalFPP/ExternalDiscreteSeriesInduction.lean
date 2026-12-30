import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.OrdinaryInductionGeometry

/-! The authorized algebraic forward assertion of SR--V Proposition 4.2.

The compensating character is the determinant of the actual selected
nonimaginary root spaces, with their actual compact coaction. It is not
specified only by its differential. No global axiom is introduced.
-/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}

local notation "g" => ℂ ⊗[ℝ] g₀

/-- One root from each nonimaginary theta-pair in the actual original
nilradical. The selected root sum has its literal compact adjoint
coaction. Its Cartan Lie action is the compact part of the adjoint
action, extended by zero on the split center. Thus its determinant is
the full character tau of SR--V 4.2, including its finite components. -/
structure HalfRootData (I : InductionGeometry G O T) where
  thetaRoot : Equiv.Perm G.cartan.root
  thetaRoot_weight : ∀ beta H, (thetaRoot beta).1 H = beta.1 (G.thetaCartan H)
  thetaRoot_involutive : Function.Involutive thetaRoot
  chosen : Finset G.cartan.root
  chosen_mem : ∀ beta ∈ chosen,
    (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule ≤ Q.u.toSubmodule ∧ thetaRoot beta ≠ beta
  chosen_exact : ∀ beta : G.cartan.root,
    (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule ≤ Q.u.toSubmodule →
      thetaRoot beta ≠ beta → (beta ∈ chosen ↔ thetaRoot beta ∉ chosen)
  halfModule : Representations.{u} I.cartanPair
  finite : FiniteDimensional ℂ halfModule.V
  embedding : halfModule.V →ₗ[ℂ] g
  embedding_injective : Function.Injective embedding
  embedding_range : LinearMap.range embedding =
    ⨆ beta : G.cartan.root, ⨆ (_ : beta ∈ chosen),
      (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule
  embedding_coaction : (embedding.rTensor T).comp halfModule.coact =
    (corestrictRationalComodule I.cartanRestriction.toCoalgHom P.adjoint).coact.comp embedding
  embedding_action : ∀ H v, embedding (halfModule.action H v) =
    ⁅(1 / 2 : ℂ) • (H.val + (G.thetaCartan H).val), embedding v⁆

attribute [instance] HalfRootData.finite

namespace HalfRootData

variable {I : InductionGeometry G O T} (K : HalfRootData I)

/-- The actual canonical compensating character, not an arbitrary
character of the same differential. -/
def tau : PairCharacter I.cartanPair := pairDeterminantCharacter K.halfModule 1

theorem tau_split_zero (H : G.splitSpace) : K.tau.differential H.val = 0 := by
  have htheta : G.thetaCartan H.val = -H.val := by
    have h := Module.End.mem_eigenspace_iff.mp H.property
    change G.thetaCartan H.val = (-1 : ℂ) • H.val at h
    simpa only [neg_one_smul] using h
  have he : K.halfModule.action H.val = 0 := by
    ext v
    apply K.embedding_injective
    change K.embedding (K.halfModule.action H.val v) = K.embedding (0 : K.halfModule.V)
    rw [map_zero, K.embedding_action]
    simp [htheta]
  change ((1 : ℕ) : ℂ) • LinearMap.trace ℂ K.halfModule.V (K.halfModule.action H.val) = 0
  rw [he, map_zero, smul_zero]

/-- The algebraic forward consequence of the separately authorized
SR--V Proposition 4.2. The character compensation is an equality for
the actual determinant character. For every compact parameter attained
by a genuine compact highest type, the actual compact-Cartan induction
is an irreducible Harish--Chandra module. This states the needed forward
assertion; it does not claim an independently defined analytic
classification of every discrete-series representation. -/
def Proposition42ForwardStatement : Prop :=
  (∀ H, K.tau.differential H = G.rhoU H - I.rhoM H) ∧
    ∀ (delta : CompactType A₀) (mu : Module.Dual ℂ D.h),
      D.IsHighestWeight delta mu → C.IsLambdaA mu alpha →
      ∀ gamma : Representations.{u} I.cartanPair,
        IsFineAt gamma (G.lambda - G.rhoU) →
        (I.data.discreteCoefficient K.tau gamma).IsHarishChandra ∧
          (I.data.discreteCoefficient K.tau gamma).IsIrreducible ∧
          ∀ (H : G.splitSpace) (v : (I.data.discreteCoefficient K.tau gamma).V),
            (I.data.discreteCoefficient K.tau gamma).action
              (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H.val) v = 0

/-- The fine character after compensation has the exact compact-Cartan
inducing differential lambda_a-rho_M on the same representation space. -/
theorem compensated_fine (h42 : K.Proposition42ForwardStatement)
    (gamma : Representations.{u} I.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU)) :
    IsFineAt (pairCharacterTwist K.tau gamma) (G.lambda - I.rhoM) := by
  apply fine_twist K.tau (G.lambda - G.rhoU) (G.lambda - I.rhoM) _ gamma hgamma
  intro H
  rw [h42.1 H]
  simp only [LinearMap.sub_apply]
  ring

/-- The supplied forward correspondence concerns the actual constructed
cohomological induction, with no replacement by an equal character. -/
theorem discrete_coefficient_properties (h42 : K.Proposition42ForwardStatement)
    (delta : CompactType A₀) (mu : Module.Dual ℂ D.h)
    (hdelta : D.IsHighestWeight delta mu) (hmu : C.IsLambdaA mu alpha)
    (gamma : Representations.{u} I.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU)) :
    (I.data.discreteCoefficient K.tau gamma).IsHarishChandra ∧
      (I.data.discreteCoefficient K.tau gamma).IsIrreducible :=
  ⟨(h42.2 delta mu hdelta hmu gamma hgamma).1,
    (h42.2 delta mu hdelta hmu gamma hgamma).2.1⟩

/-- The discrete coefficient is extended trivially over the connected
split center of the full ordinary Levi. All continuous dependence is
therefore retained in the separate actual split character. -/
theorem discrete_coefficient_split_zero (h42 : K.Proposition42ForwardStatement)
    (delta : CompactType A₀) (mu : Module.Dual ℂ D.h)
    (hdelta : D.IsHighestWeight delta mu) (hmu : C.IsLambdaA mu alpha)
    (gamma : Representations.{u} I.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
    (H : G.splitSpace) (v : (I.data.discreteCoefficient K.tau gamma).V) :
    (I.data.discreteCoefficient K.tau gamma).action
      (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H.val) v = 0 :=
  (h42.2 delta mu hdelta hmu gamma hgamma).2.2 H v

/-- The prescribed-quotient consequence of the separately authorized
SR--V Theorem 4.3. The inner Langlands realization is GIVEN, with a
surjective map onto the actual selected Levi module. The geometric
parabolics are those in InductionGeometry, and the same split
differential occurs in the actual outer ordinary induction. The fixed
X is the lowest-type correspondent supplied by the project's Theorem 2.3.
No nonzero-coordinate assumption and no uniqueness at zero are imposed.
No assertion about a left/right cohomological comparison is added. -/
def Theorem43QuotientStatement : Prop :=
  ∀ (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X), L.lambdaA = alpha →
    ∀ (gamma : Representations.{u} I.cartanPair), IsFineAt gamma (G.lambda - G.rhoU) →
    ∀ (nu : Module.Dual ℂ G.splitSpace), I.IsDominant nu →
      (∃ f : I.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
        Function.Surjective (Representations.linearMap f)) →
      ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
        (I.data.ordinaryFrom (I.data.discreteCoefficient K.tau gamma) nu)

/-- Identification of the actual discrete coefficient preserves the
prescribed quotient and the unchanged continuous parameter. -/
theorem prescribed_quotient_of_srv43
    (h43 : K.Theorem43QuotientStatement) (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X) (halpha : L.lambdaA = alpha)
    (gamma : Representations.{u} I.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
    (nu : Module.Dual ℂ G.splitSpace) (hnu : I.IsDominant nu)
    (hselected : ∃ f : I.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
      Function.Surjective (Representations.linearMap f))
    {Z : Representations.{u} I.leviPair} (e : I.data.discreteCoefficient K.tau gamma ≅ Z) :
    ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) (I.data.ordinaryFrom Z nu) :=
  I.data.prescribed_quotient_of_coefficient_iso K.tau gamma nu (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    (h43 h23 X L halpha gamma hgamma nu hnu hselected) e

end HalfRootData
end ClassicalFPP.OrdinaryInduction.SRV
