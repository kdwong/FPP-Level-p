import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCInvariant
import SharedGK.Subquotients.JointIsotypic

/-! The Hermitian and signature assertions for the specified joint representations. -/

noncomputable section
set_option autoImplicit false
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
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

/-- Use the underlying real vector space and the restriction to the real points. -/
abbrev JointForm (R : P.pairCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K (ℂ ⊗[ℝ] g₀)) (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) : Prop :=
  letI : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  letI : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  IsHermitianHarishChandraModule R.pair (realInclusion (P := P) R) Y.compactAction Y.lieAction H

variable [R : P.pairCoordinates.Presentation] [T : Q.ambientPair.Presentation]
  (X : HC.{u} R.pair)

/-- Existence of a nondegenerate invariant form in either convention. -/
theorem isHermitian_iff_hermitianOn :
    IsHermitian (P := P) R X ↔ ∃ b, HermitianOn (P := P) R X b := by
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H.toForm, X.obj.isHC_iff.mp X.property, (invariantFormEquiv (P := P) R X H).property, hH⟩
  · rintro ⟨b, _, hb, hn⟩
    exact ⟨(invariantFormEquiv (P := P) R X).symm ⟨b, hb⟩, hn⟩

variable (Z : CorrespondingLeviDatum C X μ a)

/-- Nondegenerate invariant forms exist simultaneously on the two representations. -/
def JointHermiticity : Prop :=
  (∃ H, HermitianOn (P := P) R X H) ↔ ∃ b : Z.LeviForm, b.toForm.Nondegenerate

theorem jointHermiticity_iff :
    JointHermiticity X Z ↔ Z.HermiticityPreserved := by
  let : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  let : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  exact iff_congr (isHermitian_iff_hermitianOn (P := P) X).symm Iff.rfl

/-- The prescribed pair of isotypic subspaces admits a form embedding
into the image of the bottom-layer map. -/
def EmbedsInBottomLayer (b : Z.LeviForm) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (c : ℝ) (S : Submodule ℂ Z.inducing.V) (T : Submodule ℂ X.obj.V)
    (image : Submodule ℂ X.obj.V) : Prop :=
  ∃ e : BottomLayerFormEmbedding b.toForm H c S T,
    ∀ v, (e.map v : X.obj.V) ∈ image

/-- A single nonzero real number works for the restrictions of the given
forms to every indicated pair of group isotypic subspaces. -/
def JointSignatures (image : Submodule ℂ X.obj.V :=
    Z.realization.bottomLayerImage C.ambientPoints C.leviPoints) : Prop :=
  ∀ (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (b : Z.LeviForm),
    HermitianOn (P := P) R X H → b.toForm.Nondegenerate → ∃ c : ℝ, c ≠ 0 ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight),
        Z.inducing.toJointRepresentation.ContainsType (Q.leviPresentation.action τ.action) →
        C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
          X.obj.toJointRepresentation.ContainsType (R.action σ.action)) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          EmbedsInBottomLayer X Z b H c
            (isotypic (Q.leviPresentation.action τ.action) Z.inducing.compactAction)
            (isotypic (R.action σ.action) X.obj.compactAction) image

set_option maxHeartbeats 800000 in
theorem jointSignatures_iff :
    JointSignatures X Z ↔ Z.HasBottomLayerSignatures := by
  let : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  let : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  have hl (τ : LeviCompactType B) :
      isotypic (Q.leviPresentation.action τ.action) Z.inducing.compactAction =
        τ.isotypic Z.inducing.coaction := τ.joint_isotypic Z.inducing
  have hi (σ : CompactType A₀) := σ.joint_isotypic (P := P) X
  have ho (σ : CompactType A₀) := σ.occurs_on_hc (P := P) X
  unfold JointSignatures
  simp only [hl, hi, ← LeviCompactType.occurs_iff_containsType, ← ho]
  let E := invariantFormEquiv (P := P) R X
  constructor
  · intro h H b hH hb
    exact h H.toForm b ⟨X.obj.isHC_iff.mp X.property, (E H).property, hH⟩ hb
  · rintro h H b ⟨_, hinv, hn⟩ hb
    exact h (E.symm ⟨H, hinv⟩) b hn hb

end ClassicalFPP.ABPTV
