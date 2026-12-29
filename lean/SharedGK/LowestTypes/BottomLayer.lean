import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.LeviExtension
import SharedGK.HermitianForms.JointForms

/-! Theorem 2.3 for joint actions of the given algebraic groups. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}

section
variable [R : P.pairCoordinates.Presentation] [T₀ : Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The inducing representation is simple and Harish–Chandra. The chosen
simple subquotient contains the prescribed lowest type. Both uniqueness
assertions are isomorphism assertions for the given joint representations. -/
def SelectedConstituent (C : BottomLayerCartan D Q)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀) (μ a : C.Weight)
    (induction : Representations.{u} Q.leviPair → JointRepresentation.{u} R.K 𝔤 :=
      fun Z ↦ (Q.rightCohomologicalInduction Q.degree Z).toJointRepresentation) : Prop :=
  let Y := X.obj.toJointRepresentation
  ∃ Z : CorrespondingLeviDatum C X μ a,
    let W := Z.inducing.toJointRepresentation
    let M := induction Z.inducing
    IsHarishChandraModule Q.leviPresentation.pair W.compactAction W.lieAction ∧
      W.JointlyIrreducible ∧ Y.IsJointSubquotient M R.pair ∧
      Y.ContainsType (R.action δ.action) ∧
      JointHermiticity X Z ∧ JointSignatures X Z ∧
      (∀ T : CorrespondingLeviDatum C X μ a, W.IsIsomorphic (T.inducing.toJointRepresentation)) ∧
      ∀ U : JointRepresentation.{u} R.K 𝔤, U.JointlyIrreducible →
        U.IsJointSubquotient M R.pair → U.ContainsType (R.action δ.action) →
        Y.IsIsomorphic U

/-- The assertion depends only on the joint subquotients of the induced modules. -/
theorem SelectedConstituent.of_same_subquotients {C : BottomLayerCartan D Q}
    {X : HC.{u} R.pair}
    {δ : CompactType A₀} {μ a : C.Weight}
    {I J : Representations.{u} Q.leviPair → JointRepresentation.{u} R.K 𝔤}
    (h : SelectedConstituent C X δ μ a I)
    (e : ∀ Z (U : JointRepresentation.{u} R.K 𝔤), U.IsJointSubquotient (I Z) R.pair ↔ U.IsJointSubquotient (J Z) R.pair) :
    SelectedConstituent C X δ μ a J := by
  obtain ⟨Z, hc, hs, hq, hd, herm, sig, ui, us⟩ := h
  exact ⟨Z, hc, hs, (e Z.inducing X.obj.toJointRepresentation).mp hq, hd, herm, sig, ui,
    fun X hx hsq ↦ us X hx ((e Z.inducing X).mpr hsq)⟩

theorem selected_of_statement (h23 : Theorem23Statement P) (C : BottomLayerCartan D Q)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀) (μ a : C.Weight)
    (hs : X.obj.toJointRepresentation.JointlyIrreducible) (hl : D.IsLowestJoint R X.obj.toJointRepresentation δ) (hw : D.IsHighestWeight δ μ)
    (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedConstituent C X δ μ a := by
  let G := inCoordinates (P := P.pairCoordinates) R X
  obtain ⟨Z, herm, sig, uniqueLevi, uniqueSelected⟩ :=
    h23.1 B X D Q C δ μ a (G.simple_iff.mpr hs)
      ((D.lowest_joint_iff G δ).mp hl) hw ha hq
  let M := Q.rightCohomologicalInduction Q.degree Z.inducing
  have selected := (Representations.joint_subquotient_iff G M).mpr Z.selected
  have unique := Representations.unique_joint_constituent G M δ uniqueSelected
  exact ⟨Z, Z.harishChandra,
    Z.inducing.simple_iff.mp Z.irreducible, selected, hl.1,
    (jointHermiticity_iff X Z).mpr herm, (jointSignatures_iff X Z).mpr sig,
    fun T ↦ (Langlands.HarishChandra.GK.nonempty_iso_iff Z.inducing T.inducing).mp (uniqueLevi T), unique⟩

/-- For the full parabolic the same joint representation, compact type,
isotypic subspaces and invariant forms occur on both sides. -/
def FullConstituent (D : CompactWeightData P)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀) : Prop :=
  let Z := (𝟭 (HC.{u} R.pair)).obj X
  Z = X ∧ Z.obj.toJointRepresentation = X.obj.toJointRepresentation ∧
    ((∃ H, HermitianOn (P := P) R X H) ↔ IsHermitian (P := P) R Z) ∧
    D.IsLowestJoint R Z.obj.toJointRepresentation δ ∧
    (∀ τ : CompactType A₀, τ.isotypic (inCoordinates (P := P.pairCoordinates) R Z).coaction =
      isotypic (R.action τ.action) X.obj.compactAction) ∧
    ∀ H : InvariantHermitianForm (P := P) R X,
      ∃ b : InvariantHermitianForm (P := P) R Z, b.toForm = H.toForm

theorem full_of_statement (h23 : Theorem23Statement P) (D : CompactWeightData P)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀) (hl : D.IsLowestJoint R X.obj.toJointRepresentation δ) :
    FullConstituent D X δ := by
  let G := inCoordinates (P := P.pairCoordinates) R X
  obtain ⟨e, herm, low, types, forms⟩ :=
    h23.2 X D δ ((D.lowest_joint_iff G δ).mp hl)
  exact ⟨e, rfl, (isHermitian_iff_hermitianOn (P := P) X).symm.trans herm,
    (D.lowest_joint_iff G δ).mpr low,
    fun τ ↦ (types τ).trans (τ.joint_isotypic (P := P) X).symm, forms⟩

end

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- All algebraic presentations of the two cases of Theorem 2.3. -/
def JointStatement (P : CartanPair A₀ g₀) : Prop :=
  (∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B] (D : CompactWeightData P)
    (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.Presentation)
    (L : Q.leviPair.Presentation)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀) (μ a : C.Weight),
    X.obj.toJointRepresentation.JointlyIrreducible → D.IsLowestJoint R X.obj.toJointRepresentation δ → D.IsHighestWeight δ μ →
    C.IsLambdaA μ a → C.ContainsLambdaAParabolic a →
      letI : P.pairCoordinates.Presentation := R
      letI := extendLevi Q L
      SelectedConstituent C X δ μ a) ∧
  ∀ (D : CompactWeightData P) (R : P.pairCoordinates.Presentation)
    (X : HC.{u} R.pair)
    (δ : CompactType A₀), D.IsLowestJoint R X.obj.toJointRepresentation δ →
      letI : P.pairCoordinates.Presentation := R
      FullConstituent D X δ

theorem jointStatement_of_statement
    (h23 : ∀ [R : P.pairCoordinates.Presentation], Theorem23Statement P) : JointStatement P := by
  constructor
  · intro B _ _ D Q C R L X δ μ a hs hl hw ha hq
    letI : P.pairCoordinates.Presentation := R
    letI := extendLevi Q L
    exact selected_of_statement h23 C X δ μ a hs hl hw ha hq
  · intro D R X δ hl
    letI : P.pairCoordinates.Presentation := R
    exact full_of_statement h23 D X δ hl

end ClassicalFPP.ABPTV
