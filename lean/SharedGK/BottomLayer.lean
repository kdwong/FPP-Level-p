import SharedGK.JointForms

/-! Theorem 2.3 for joint actions of the given algebraic groups. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The inducing representation is simple and Harish–Chandra. The chosen
simple subquotient contains the prescribed lowest type. Both uniqueness
assertions are isomorphism assertions for the given joint representations. -/
def SelectedConstituent (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (L : Q.leviPair.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀) (μ a : C.Weight)
    (induction : GKModule.{u} Q.leviPair → JointRepresentation.{u} R.K 𝔤 :=
      fun Z ↦ (Q.rightCohomologicalInduction Q.degree Z).joint R) : Prop :=
  let X := HarishChandraAction.fromJoint R Y hY
  ∃ Z : CorrespondingLeviDatum C X μ a,
    let W := Z.inducing.joint L
    let M := induction Z.inducing
    IsHarishChandraModule L.pair W.compactAction W.lieAction ∧
      W.JointlyIrreducible ∧ Y.IsJointSubquotient M R.pair ∧
      Y.ContainsType (R.action δ.action) ∧
      JointHermiticity R Y hY Z ∧ JointSignatures R L Y hY Z ∧
      (∀ T : CorrespondingLeviDatum C X μ a, W.IsIsomorphic (T.inducing.joint L)) ∧
      ∀ U : JointRepresentation.{u} R.K 𝔤, U.JointlyIrreducible →
        U.IsJointSubquotient M R.pair → U.ContainsType (R.action δ.action) →
        Y.IsIsomorphic U

/-- The assertion depends only on the joint subquotients of the induced modules. -/
theorem SelectedConstituent.of_same_subquotients {C : BottomLayerCartan D Q}
    {R : P.pairCoordinates.toGKCoordinates.Presentation}
    {L : Q.leviPair.toGKCoordinates.Presentation}
    {Y : JointRepresentation.{u} R.K 𝔤}
    {hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction}
    {δ : CompactType A₀} {μ a : C.Weight}
    {I J : GKModule.{u} Q.leviPair → JointRepresentation.{u} R.K 𝔤}
    (h : SelectedConstituent C R L Y hY δ μ a I)
    (e : ∀ Z (U : JointRepresentation.{u} R.K 𝔤), U.IsJointSubquotient (I Z) R.pair ↔ U.IsJointSubquotient (J Z) R.pair) :
    SelectedConstituent C R L Y hY δ μ a J := by
  obtain ⟨Z, hc, hs, hq, hd, herm, sig, ui, us⟩ := h
  exact ⟨Z, hc, hs, (e Z.inducing Y).mp hq, hd, herm, sig, ui,
    fun X hx hsq ↦ us X hx ((e Z.inducing X).mpr hsq)⟩

theorem selected_of_statement (h23 : Theorem23Statement P) (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (L : Q.leviPair.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Y.JointlyIrreducible) (hl : D.IsLowestJoint R Y δ) (hw : D.IsHighestWeight δ μ)
    (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedConstituent C R L Y hY δ μ a := by
  let X := HarishChandraAction.fromJoint R Y hY
  have e : X.toGKModule.joint R = Y := HarishChandraAction.fromJoint_joint R Y hY
  obtain ⟨Z, herm, sig, uniqueLevi, uniqueSelected⟩ :=
    h23.1 B Y.V X D Q C δ μ a
      ((HarishChandraAction.fromJoint_irreducible R Y hY).mpr hs)
      ((D.lowest_fromJoint R Y hY δ).mp hl) hw ha hq
  let M := Q.rightCohomologicalInduction Q.degree Z.inducing
  have selected := (GKModule.joint_subquotient_iff R X.toGKModule M).mpr Z.selected
  have unique := GKModule.unique_joint_constituent R X.toGKModule M δ uniqueSelected
  rw [e] at selected unique
  exact ⟨Z, (Z.inducing.isHC L).mp Z.harishChandra,
    (Z.inducing.simple_iff L).mp Z.irreducible, selected, hl.1,
    (jointHermiticity_iff R Y hY Z).mpr herm, (jointSignatures_iff R L Y hY Z).mpr sig,
    fun T ↦ (GKModule.nonempty_iso_iff L Z.inducing T.inducing).mp (uniqueLevi T), unique⟩

/-- For the full parabolic the same joint representation, compact type,
isotypic subspaces and invariant forms occur on both sides. -/
def FullConstituent (D : CompactWeightData P)
    (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀) : Prop :=
  let X := HarishChandraAction.fromJoint R Y hY
  ∃ Z : HarishChandraAction P Y.V, Z = X ∧ Z.toGKModule.joint R = Y ∧
    ((∃ H, JointForm R Y H) ↔ Z.IsHermitian) ∧
    D.IsLowestJoint R (Z.toGKModule.joint R) δ ∧
    (∀ τ : CompactType A₀, τ.isotypic Z.compactAction =
      isotypic (R.action τ.action) Y.compactAction) ∧
    ∀ H : X.InvariantHermitianForm, ∃ b : Z.InvariantHermitianForm, b.toForm = H.toForm

theorem full_of_statement (h23 : Theorem23Statement P) (D : CompactWeightData P)
    (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀) (hl : D.IsLowestJoint R Y δ) :
    FullConstituent D R Y hY δ := by
  let X := HarishChandraAction.fromJoint R Y hY
  obtain ⟨Z, e, herm, low, types, forms⟩ :=
    h23.2 Y.V X D δ ((D.lowest_fromJoint R Y hY δ).mp hl)
  have he : Z.toGKModule.joint R = Y := by
    rw [e]
    exact HarishChandraAction.fromJoint_joint R Y hY
  let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  exact ⟨Z, e, he, (HarishChandraAction.fromJoint_hermitian R Y hY).symm.trans herm,
    (D.lowest_joint_iff R Z.toGKModule δ).mpr low,
    fun τ ↦ (types τ).trans (τ.joint_isotypic R Y hY).symm, forms⟩

/-- All algebraic presentations of the two cases of Theorem 2.3. -/
def JointStatement (P : CartanPair A₀ g₀) : Prop :=
  (∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B] (D : CompactWeightData P)
    (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (L : Q.leviPair.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀) (μ a : C.Weight),
    Y.JointlyIrreducible → D.IsLowestJoint R Y δ → D.IsHighestWeight δ μ →
    C.IsLambdaA μ a → C.ContainsLambdaAParabolic a → SelectedConstituent C R L Y hY δ μ a) ∧
  ∀ (D : CompactWeightData P) (R : P.pairCoordinates.toGKCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)
    (δ : CompactType A₀), D.IsLowestJoint R Y δ → FullConstituent D R Y hY δ

theorem jointStatement_of_statement (h23 : Theorem23Statement P) : JointStatement P :=
  ⟨fun _ _ _ _ _ C ↦ selected_of_statement h23 C, full_of_statement h23⟩

end ClassicalFPP.ABPTV
