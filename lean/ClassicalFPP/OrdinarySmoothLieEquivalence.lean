import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothSectionEquivalence
import ClassicalFPP.OrdinarySmoothQuotientTransport

/-! The differentiated action and the prescribed quotient of normalized sections. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable {D G EG HG V : Type} [Group D] [Group G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace G] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

variable
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    {K : Type} [Group K] (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (p : D →* G) (k : K →* G) (σ : Representation ℂ D V) (a : Z.V →ₗ[ℂ] V)
    (Γ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ
      (smoothCompactFiniteSections (IG := IG) p k σ).toSubmodule)

/-- A compact equivalence preserving the value of every section on the
compact group and intertwining the differentiated actions transports
each prescribed quotient to the same target. -/
abbrev HasNormalizedLieEquivalence : Prop :=
  let X := (N.parameterFunctor χ P.preservesBracket).obj Z
  let π : Representation ℂ K X.V := (pointRepresentation X.coaction).comp ε
  let W := smoothCompactFiniteSections (IG := IG) p k σ
  ∃ e : Representation.Equiv π W.toRepresentation,
    (∀ z u, (e z).val.val (k u) = a (N.parameterEvaluation P.preservesBracket χ Z (π u z))) ∧
    (∀ Y z, e (X.action Y z) = Γ Y (e z)) ∧
    ∀ (Q : Representations P.pairCoordinates) (q : X ⟶ Q),
      Function.Surjective (Representations.linearMap q) →
      ∃ q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Q.coaction).comp ε),
        Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
          ∀ z, q' (e z) = Representations.linearMap q z

/-- Given the compact comparison, it suffices to prove equivariance for
the Lie algebra from the evaluation identity at the identity element. -/
theorem normalizedLieEquivalence_of_evaluation
    (h : HasNormalizedSectionEquivalence (IG := IG) P M N χ Z ε p k σ a)
    (hLie :
      let X := (N.parameterFunctor χ P.preservesBracket).obj Z
      let π : Representation ℂ K X.V := (pointRepresentation X.coaction).comp ε
      let W := smoothCompactFiniteSections (IG := IG) p k σ
      ∀ j : π.IntertwiningMap W.toRepresentation,
        (∀ z, (j z).val.val 1 = a (N.parameterEvaluation P.preservesBracket χ Z z)) →
        ∀ Y z, j (X.action Y z) = Γ Y (j z)) :
    HasNormalizedLieEquivalence (IG := IG) P M N χ Z ε p k σ a Γ := by
  let X := (N.parameterFunctor χ P.preservesBracket).obj Z
  let π : Representation ℂ K X.V := (pointRepresentation X.coaction).comp ε
  let W := smoothCompactFiniteSections (IG := IG) p k σ
  refine Exists.elim h fun e he ↦ ?_
  have h₁ (z : X.V) : (e z).val.val 1 = a (N.parameterEvaluation P.preservesBracket χ Z z) := by
    have hx : π 1 z = z := congrArg (fun f : Module.End ℂ X.V ↦ f z) (map_one π)
    exact (congrArg (e z).val.val (map_one k).symm).trans
      ((he z 1).trans (congrArg (fun t : X.V ↦ a (N.parameterEvaluation P.preservesBracket χ Z t)) hx))
  have hL := hLie e.toIntertwiningMap h₁
  exact ⟨e, he, hL, fun Q q hq ↦
    OrdinaryInduction.prescribedQuotient_through_smoothComparison
      (P := P.pairCoordinates) (W := ↥W.toSubmodule) X Q ε W.toRepresentation Γ e hL q hq⟩

/-- The two surjections agree after composition with the prescribed
equivalence, both on the compact group and on the Lie algebra. -/
abbrev HasNormalizedSmoothQuotient (Y : Representations.{0} P.pairCoordinates) : Prop :=
  let X := (N.parameterFunctor χ P.preservesBracket).obj Z
  let π : Representation ℂ K X.V := (pointRepresentation X.coaction).comp ε
  let W := smoothCompactFiniteSections (IG := IG) p k σ
  ∃ (q : X ⟶ Y) (e : Representation.Equiv π W.toRepresentation)
    (q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Y.coaction).comp ε)),
    Function.Surjective (Representations.linearMap q) ∧ Function.Surjective q' ∧
    (∀ z u, (e z).val.val (k u) = a (N.parameterEvaluation P.preservesBracket χ Z (π u z))) ∧
    (∀ V z, e (X.action V z) = Γ V (e z)) ∧
    (∀ V w, q' (Γ V w) = Y.action V (q' w)) ∧
    ∀ z, q' (e z) = Representations.linearMap q z

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem normalizedSmoothQuotient_of_equivalence
    (h : HasNormalizedLieEquivalence (IG := IG) P M N χ Z ε p k σ a Γ)
    (Y : Representations.{0} P.pairCoordinates)
    (q : (N.parameterFunctor χ P.preservesBracket).obj Z ⟶ Y)
    (hq : Function.Surjective (Representations.linearMap q)) :
    HasNormalizedSmoothQuotient (IG := IG) P M N χ Z ε p k σ a Γ Y := by
  refine Exists.elim h fun e he ↦ ?_
  refine (he.2.2 Y q hq).elim fun q' hq' ↦ ?_
  exact ⟨q, e, q', hq, hq'.1, he.1, he.2.1, hq'.2.1, hq'.2.2⟩

end ClassicalFPP.CartanPair
