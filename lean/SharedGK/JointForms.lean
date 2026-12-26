import SharedGK.JointIsotypic

/-! The Hermitian and signature assertions for the specified joint representations. -/

noncomputable section
set_option autoImplicit false
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q} {μ a : C.Weight}
  (R : P.pairCoordinates.toGKCoordinates.Presentation)
  (L : Q.leviPair.toGKCoordinates.Presentation)
  (Y : JointRepresentation.{u} R.K (ℂ ⊗[ℝ] g₀))
  (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)

/-- Use the underlying real vector space and the restriction to the real points. -/
abbrev JointForm (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) : Prop :=
  letI : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  letI : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  IsHermitianHarishChandraModule R.pair (realInclusion (P := P) R) Y.compactAction Y.lieAction H

variable (Z : CorrespondingLeviDatum C (HarishChandraAction.fromJoint (P := P) R Y hY) μ a)

/-- Nondegenerate invariant forms exist simultaneously on the two representations. -/
def JointHermiticity : Prop :=
  (∃ H, JointForm R Y H) ↔ ∃ b : Z.LeviForm, b.toForm.Nondegenerate

theorem jointHermiticity_iff :
    JointHermiticity R Y hY Z ↔ Z.HermiticityPreserved := by
  let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  exact iff_congr (HarishChandraAction.fromJoint_hermitian R Y hY).symm Iff.rfl

/-- The prescribed pair of isotypic subspaces admits a form embedding
into the image of the bottom-layer map. -/
def EmbedsInBottomLayer (b : Z.LeviForm) (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ)
    (c : ℝ) (S : Submodule ℂ Z.inducing.V) (T : Submodule ℂ Y.V)
    (image : Submodule ℂ Y.V) : Prop :=
  ∃ e : BottomLayerFormEmbedding b.toForm H c S T,
    ∀ v, (e.map v : Y.V) ∈ image

/-- A single nonzero real number works for the restrictions of the given
forms to every indicated pair of group isotypic subspaces. -/
def JointSignatures (image : Submodule ℂ Y.V :=
    Z.realization.bottomLayerImage C.ambientPoints C.leviPoints) : Prop :=
  ∀ (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) (b : Z.LeviForm),
    JointForm R Y H → b.toForm.Nondegenerate → ∃ c : ℝ, c ≠ 0 ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight),
        (Z.inducing.joint L).ContainsType (L.action τ.action) →
        C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
          Y.ContainsType (R.action σ.action)) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          EmbedsInBottomLayer R Y hY Z b H c
            (isotypic (L.action τ.action) (Z.inducing.joint L).compactAction)
            (isotypic (R.action σ.action) Y.compactAction) image

set_option maxHeartbeats 800000 in
theorem jointSignatures_iff :
    JointSignatures R L Y hY Z ↔ Z.HasBottomLayerSignatures := by
  let : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  let : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  have hl (τ : LeviCompactType B) :
      isotypic (L.action τ.action) (L.action Z.inducing.coaction) =
        τ.isotypic Z.inducing.coaction := τ.joint_isotypic L Z.inducing
  have hi (σ : CompactType A₀) := σ.joint_isotypic R Y hY
  have ho (σ : CompactType A₀) := σ.occurs_fromJoint R Y hY
  unfold JointSignatures
  simp only [hl, hi, ← LeviCompactType.occurs_iff_containsType, ← ho]
  let E := HarishChandraAction.invariantFormEquiv R Y hY
  constructor
  · intro h H b hH hb
    exact h H.toForm b ⟨hY, (E H).property, hH⟩ hb
  · rintro h H b ⟨_, hinv, hn⟩ hb
    exact h (E.symm ⟨H, hinv⟩) b hn hb

end ClassicalFPP.ABPTV
