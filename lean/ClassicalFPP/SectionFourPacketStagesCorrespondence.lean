import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

noncomputable section
open CategoryTheory LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}

/-- The ambient compact parameter set is the image of the actual
highest-weight parameter under the specified chamber projection. -/
def IsAmbientPacketParameter (C : BottomLayerCartan D Q) (α : C.Weight) : Prop :=
  ∃ (δ : CompactType A₀) (μ : C.Weight), D.IsHighestWeight δ μ ∧ C.IsLambdaA μ α

def HasAmbientPacketType (C : BottomLayerCartan D Q) (α : C.Weight)
    (X : PairModule.{u} P.algebraicPair) : Prop :=
  ∃ (δ : CompactType A₀) (μ : C.Weight), δ.Occurs X.coaction ∧
    D.IsHighestWeight δ μ ∧ C.IsLambdaA μ α

def InAmbientAdmissiblePacket (C : BottomLayerCartan D Q) (α : C.Weight)
    (X : PairModule.{u} P.algebraicPair) : Prop :=
  X.IsHarishChandra ∧ X.IsIrreducible ∧
    ∃ (δ : CompactType A₀) (μ : C.Weight), D.IsLowest X.coaction δ ∧
      D.IsHighestWeight δ μ ∧ C.IsLambdaA μ α

/-- The actual normalized middle-degree induction subquotient relation. -/
def GlobalInductionSubquotient (Q : ProperThetaStableParabolic P B)
    (Z : PairModule.{u} Q.leviPair) (X : PairModule.{u} P.algebraicPair) : Prop :=
  SectionThree.IsPairSubquotient X (Q.rightCohomologicalInduction Q.degree Z)

/-- The global packet bijection of SRV, Theorem 2.13(b), characterized
in both directions by actual normalized-induction subquotients. -/
def GlobalLowestTypeCorrespondence (C : BottomLayerCartan D Q) (α : C.Weight) : Prop :=
  (∀ Z : PairModule.{u} Q.leviPair,
    InLeviAdmissiblePacket C (α - Q.rhoU.comp C.includeCompact) Z →
      ∃ X : PairModule.{u} P.algebraicPair, InAmbientAdmissiblePacket C α X ∧
        GlobalInductionSubquotient Q Z X ∧
        ∀ X' : PairModule.{u} P.algebraicPair, X'.IsHarishChandra → X'.IsIrreducible →
          HasAmbientPacketType C α X' → GlobalInductionSubquotient Q Z X' → Nonempty (X ≅ X')) ∧
  (∀ X : PairModule.{u} P.algebraicPair, InAmbientAdmissiblePacket C α X →
    ∃ Z : PairModule.{u} Q.leviPair,
      InLeviAdmissiblePacket C (α - Q.rhoU.comp C.includeCompact) Z ∧
        GlobalInductionSubquotient Q Z X ∧
        ∀ Z' : PairModule.{u} Q.leviPair,
          InLeviAdmissiblePacket C (α - Q.rhoU.comp C.includeCompact) Z' →
          GlobalInductionSubquotient Q Z' X → Nonempty (Z ≅ Z'))

/-- The relation-level content of the supplied lowest-type theorem and
its induction-in-stages compatibility (SRV, Theorem 2.13(b), with
Proposition 2.12). All modules are universally quantified and all
subquotient relations use the actual normalized induction functors.
No distinguished ambient representation or spectral allocation occurs.
This is an external-input statement, not an axiom or a proved consequence
of the older, weaker statement of Theorem 2.3. -/
def Theorem23PacketStagesStatement (P : CartanPair A₀ g₀) : Prop :=
  (∀ (B : Type u) [CommRing B] [HopfAlgebra ℂ B] (D : CompactWeightData P)
    (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q) (α : C.Weight),
    IsAmbientPacketParameter C α → C.ContainsLambdaAParabolic α →
      GlobalLowestTypeCorrespondence C α) ∧
  Theorem23ReductiveLowestTypeStatement P ∧
  ∀ (B₁ B₂ : Type u) [CommRing B₁] [HopfAlgebra ℂ B₁]
    [CommRing B₂] [HopfAlgebra ℂ B₂] (D : CompactWeightData P)
    (Q₁ : ProperThetaStableParabolic P B₁) (Q₂ : ProperThetaStableParabolic P B₂)
    (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)
    (N : NestedNormalizedParabolicData Q₁ Q₂) (α : C₁.Weight),
    C₁.ContainsLambdaAParabolic α → C₂.ContainsLambdaAParabolic α →
    ∀ (Z₁ : PairModule.{u} Q₁.leviPair) (Z₂ : PairModule.{u} Q₂.leviPair)
      (X : PairModule.{u} P.algebraicPair),
      InLeviAdmissiblePacket C₁ (α - Q₁.rhoU.comp C₁.includeCompact) Z₁ →
      InLeviAdmissiblePacket C₂ (α - Q₂.rhoU.comp C₂.includeCompact) Z₂ →
      InAmbientAdmissiblePacket C₁ α X →
      RelativePacketSubquotient N C₂ (α - Q₂.rhoU.comp C₂.includeCompact) Z₁ Z₂ →
        (GlobalInductionSubquotient Q₁ Z₁ X ↔ GlobalInductionSubquotient Q₂ Z₂ X)

theorem globalLowestType_inducing_iso
    {C : BottomLayerCartan D Q} {α : C.Weight}
    (h : GlobalLowestTypeCorrespondence C α)
    {X : PairModule.{u} P.algebraicPair} (hX : InAmbientAdmissiblePacket C α X)
    {Z Z' : PairModule.{u} Q.leviPair}
    (hZ : InLeviAdmissiblePacket C (α - Q.rhoU.comp C.includeCompact) Z)
    (hZ' : InLeviAdmissiblePacket C (α - Q.rhoU.comp C.includeCompact) Z')
    (hs : GlobalInductionSubquotient Q Z X) (hs' : GlobalInductionSubquotient Q Z' X) :
    Nonempty (Z ≅ Z') := by
  obtain ⟨W, _, _, hu⟩ := h.2 X hX
  obtain ⟨e⟩ := hu Z hZ hs
  obtain ⟨e'⟩ := hu Z' hZ' hs'
  exact ⟨e.symm ≪≫ e'⟩

variable {B₁ B₂ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂]
  {Q₁ : ProperThetaStableParabolic P B₁} {Q₂ : ProperThetaStableParabolic P B₂}
  {C₁ : BottomLayerCartan D Q₁} {C₂ : BottomLayerCartan D Q₂}

/-- The universal packet diagram identifies a genuine relative inducing
module with the originally selected fine module. The identification uses
actual selected-subquotient relations and packet injectivity. -/
theorem selectedFine_iso_relative_inducing
    (h23 : Theorem23PacketStagesStatement P)
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HCModule P V}
    {μ α : C₁.Weight} (δ : CompactType A₀) (hX : X.IsIrreducible)
    (hδ : D.IsLowest X.compactAction δ) (hμ : D.IsHighestWeight δ μ)
    (ha : C₁.IsLambdaA μ α)
    (hc₁ : C₁.ContainsLambdaAParabolic α) (hc₂ : C₂.ContainsLambdaAParabolic α)
    (Z₁ : CorrespondingLeviDatum C₁ X μ α) (Z₂ : CorrespondingLeviDatum C₂ X μ α)
    (W : PairModule.{u} Q₁.leviPair)
    (hW : InLeviAdmissiblePacket C₁ (α - Q₁.rhoU.comp C₁.includeCompact) W)
    (hs : RelativePacketSubquotient N C₂ (α - Q₂.rhoU.comp C₂.includeCompact) W Z₂.inducing) :
    Nonempty (Z₁.inducing ≅ W) := by
  have hp : IsAmbientPacketParameter C₁ α := ⟨δ, μ, hμ, ha⟩
  have hpacket : InAmbientAdmissiblePacket C₁ α X.toPairModule :=
    ⟨⟨X.finitelyGenerated, X.admissible⟩, hX, δ, μ, hδ, hμ, ha⟩
  have hglobal := h23.1 B₁ D Q₁ C₁ α hp hc₁
  have hWglobal : GlobalInductionSubquotient Q₁ W X.toPairModule :=
    (h23.2.2 B₁ B₂ D Q₁ Q₂ C₁ C₂ N α hc₁ hc₂ W Z₂.inducing X.toPairModule
      hW (correspondingLeviDatum_mem_packet Z₂) hpacket hs).mpr Z₂.selected
  exact globalLowestType_inducing_iso hglobal hpacket (correspondingLeviDatum_mem_packet Z₁)
    hW Z₁.selected hWglobal

end ClassicalFPP.SectionFour
