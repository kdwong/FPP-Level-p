import ClassicalFPP.SectionFourZeroLeviPair
import ClassicalFPP.SectionFourContentLeviProductForm
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.SectionFourZeroGradePair

/-! The original real form on the residual zero-grade symplectic factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

private theorem inverseCoordinate_conjugation
    {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (φ : A ≃ₐc[ℂ] B) (γA : CoordinateConjugation A) (γB : CoordinateConjugation B)
    (hφ : ∀ x, φ (γA.equiv x) = γB.equiv (φ x)) (x : B) :
    φ.symm (γB.equiv x) = γA.equiv (φ.symm x) := by
  apply φ.injective
  change φ (φ.symm (γB.equiv x)) = φ (γA.equiv (φ.symm x))
  rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]

section Transport

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates A g) [P.Presentation] (Q : GKCoordinates B h) [Q.Presentation]
    (φ : A ≃ₐc[ℂ] B) (j : h ≃ₗ⁅ℂ⁆ g) (Γ : PairConjugation P) (γ : PairConjugation Q)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : B →ₐ[ℂ] ℂ) (z : h),
      j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j z))
    (hB : AlgebraicPointsSeparate B) (X : Representations.{0} P)

local notation "T₀" => pairCoordinateTransport P Q φ.toBialgHom j.toLieHom hinc hadj hB X

/-- The transported module admits an invariant form with the same values as H. -/
abbrev HasTransportedForm (H : X.InvariantHermitianForm Γ) : Prop :=
  ∃ K : (T₀).InvariantHermitianForm γ, K.toForm = H.toForm

/-- The original module admits an invariant form with the same values as H. -/
abbrev HasDescendedForm (H : (T₀).InvariantHermitianForm γ) : Prop :=
  ∃ K : X.InvariantHermitianForm Γ, K.toForm = H.toForm

variable (hLie : ∀ z, j (γ.lie z) = Γ.lie (j z))
    (hCompact : ∀ x, φ (Γ.coordinate.equiv x) = γ.coordinate.equiv (φ x))

include hLie hCompact

private theorem transportForm (H : X.InvariantHermitianForm Γ) :
    HasTransportedForm P Q φ j Γ γ hinc hadj hB X H := by
  have hform := exists_pairCoordinateTransport_form P Q φ.toBialgHom j.toLieHom
    j.injective Γ γ.coordinate γ.lie hLie hCompact hinc hadj hB X H
  obtain ⟨K, hK⟩ := hform
  exact ⟨{ toForm := K.toForm
           hermitian := K.hermitian
           lieInvariant := K.lieInvariant
           compactInvariant := K.compactInvariant }, hK⟩

private theorem descendForm (H : (T₀).InvariantHermitianForm γ) :
    HasDescendedForm P Q φ j Γ γ hinc hadj hB X H := by
  refine ⟨{ toForm := H.toForm
            hermitian := H.hermitian
            lieInvariant := ?_
            compactInvariant := ?_ }, rfl⟩
  · intro x v w
    have he := H.lieInvariant (j.symm x) v w
    change H.toForm (X.action (j (j.symm x)) v) w =
      H.toForm v (-X.action (j (γ.lie (j.symm x))) w) at he
    rw [hLie, j.apply_symm_apply] at he
    exact he
  · intro p v w
    let q := toConv (p.ofConv.comp φ.symm.toAlgEquiv.toAlgHom)
    have hp : q.ofConv.comp φ.toBialgHom.toAlgHom = p.ofConv :=
      AlgHom.ext fun x ↦ congrArg p.ofConv (φ.symm_apply_apply x)
    have hq := coordinatePoint_pull_conjugation φ.toBialgHom Γ.coordinate γ.coordinate hCompact q
    have hbar : (γ.coordinate.point q).ofConv.comp φ.toBialgHom.toAlgHom =
        (Γ.coordinate.point p).ofConv := by
      have he := congrArg WithConv.ofConv hq
      change (Γ.coordinate.point (toConv (q.ofConv.comp φ.toBialgHom.toAlgHom))).ofConv = _ at he
      rw [hp, WithConv.toConv_ofConv] at he
      exact he.symm
    have he := H.compactInvariant q v w
    rw [pairCoordinateTransport_coaction] at he
    have hv := pairCoordinate_corestrict_atPoint φ.toBialgHom X.coaction
      (γ.coordinate.point q).ofConv v
    have hw := pairCoordinate_corestrict_atPoint φ.toBialgHom X.coaction q.ofConv w
    rw [hbar] at hv
    rw [hp] at hw
    exact (congrArg₂ (fun a b : X.V ↦ H.toForm a b) hv hw).symm.trans he

end Transport

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => originalGradedLeviPair n (0 : Fin n → ℝ)
local notation "ΓL" => originalGradedLeviPairConjugation n (0 : Fin n → ℝ)
local notation "Γ" => originalSymplecticPairConjugation n
local notation "φ" => compactConstantLevelOriginalEquiv n 0

/-- The zero-Levi identification respects the original real Lie conjugation. -/
theorem originalZeroLeviLieEquiv_conjugation (x : g) :
    (originalZeroLeviLieEquiv n).symm ((Γ).lie x) =
      (ΓL).lie ((originalZeroLeviLieEquiv n).symm x) := by
  apply Subtype.ext
  have he (z : g) : ((originalZeroLeviLieEquiv n).symm z : g) = z :=
    (originalZeroLeviLieEquiv n).apply_symm_apply z
  change ((originalZeroLeviLieEquiv n).symm ((Γ).lie x) : g) =
    realLieConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)
      ((originalZeroLeviLieEquiv n).symm x : g)
  rw [he, he]
  rfl

/-- The original compact coordinate identification respects real conjugation. -/
theorem originalZeroLeviCoordinate_conjugation
    (x : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (0 : Fin n → ℝ)) :
    (φ).symm ((ΓL).coordinate.equiv x) = (Γ).coordinate.equiv ((φ).symm x) := by
  apply inverseCoordinate_conjugation (φ) (Γ).coordinate (ΓL).coordinate _ x
  intro z
  change (φ).toBialgHom ((Γ).coordinate.equiv z) =
    (ΓL).coordinate.equiv ((φ).toBialgHom z)
  rw [compactConstantLevelOriginalEquiv_restriction]
  exact compactLeviComplexRestriction_conjugation n (0 : Fin n → ℝ) z

/-- The actual invariant form on the residual factor retains all its
values when the factor is viewed as an original symplectic representation. -/
theorem exists_originalZeroLeviModule_form (Y : Representations.{0} (L))
    (H : Y.InvariantHermitianForm (ΓL)) :
    HasTransportedForm (L) (originalSymplecticCartanPair n).pairCoordinates (φ).symm (originalZeroLeviLieEquiv n).symm (ΓL) (Γ)
      (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
      (compactCoordinateAlgebraicPointsSeparate n) Y H :=
  transportForm (L) (originalSymplecticCartanPair n).pairCoordinates (φ).symm (originalZeroLeviLieEquiv n).symm (ΓL) (Γ)
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y
    (originalZeroLeviLieEquiv_conjugation n) (originalZeroLeviCoordinate_conjugation n) H

/-- An invariant form on the original residual symplectic module has
the same values when regarded on the actual zero-graded factor. -/
theorem exists_zeroGradeModule_form_inverse (c : Fin n → ℝ) (hc : c = 0)
    (Y : Representations.{0} (originalGradedLeviPair n c))
    (H : (zeroGradeModule c hc Y).InvariantHermitianForm (Γ)) :
    HasDescendedForm (originalGradedLeviPair n c) (originalSymplecticCartanPair n).pairCoordinates (zeroGradeCoordinateEquiv c hc)
      (zeroGradeLieEquiv c hc) (originalGradedLeviPairConjugation n c) (Γ)
      (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
      (compactCoordinateAlgebraicPointsSeparate n) Y H := by
  refine descendForm (originalGradedLeviPair n c) (originalSymplecticCartanPair n).pairCoordinates (zeroGradeCoordinateEquiv c hc)
    (zeroGradeLieEquiv c hc) (originalGradedLeviPairConjugation n c) (Γ)
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) Y ?_ ?_ H
  · subst c
    exact originalZeroLeviLieEquiv_conjugation n
  · subst c
    exact originalZeroLeviCoordinate_conjugation n

end ClassicalFPP.SectionFour
