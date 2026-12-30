import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourSelectedZeroFactor
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourCentralZeroFibreLineWeight

/-! The prescribed zero-content factor has exactly the sign lines
required in the central normal form. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

open private change_fine_character from ClassicalFPP.SectionFourCentralZeroFineClassification

abbrev HasPrescribedSignQuotient {r : ℕ} (j : ℕ)
    (Y : HC.{0} (splitSymplecticPresentation r).pair) : Prop :=
    ∃ (T : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.obj
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule T.val) ν)

private theorem prescribed_sign_of_line {r j : ℕ}
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ) (hc : IsCompactParameter μ 0)
    (hline : j ≤ r ∧ μ = centralLineWeight r j)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest
        (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ)))) :
    HasPrescribedSignQuotient j Y := by
  obtain ⟨δ, hlow, hw⟩ := hδ
  obtain ⟨γ, hγ, hdim, hocc, ν, hdom, hq, _⟩ := hSRV Y μ hμ δ hY hlow hw hc
  have hwline : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))) := by
    simpa only [hline.2, centralLineWeight] using hw
  obtain ⟨T, ⟨e⟩⟩ := centralZero_fine_occurrence_sign_subset hline.1 δ hwline γ hγ hdim hocc
  exact ⟨T, ν, hdom, hY, change_fine_character (originalZeroFinePrincipalData r) ν e
    (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) hq⟩


open private compactSource zeroGradeRealizedCoaction from ClassicalFPP.SectionFourSelectedZeroFactor
open ClassicalFPP.RationalComodule
section Coordinates

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] (U : GKCoordinates A g₁) [U.Presentation]
  (W : GKCoordinates B g₂) [R : W.Presentation]
  (φ : A →ₐc[ℂ] B) (j : g₂ →ₗ⁅ℂ⁆ g₁)
  (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D))
  (ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z))
  (hp : AlgebraicPointsSeparate B) (Z : Representations.{0} U)

local notation "T" => pairCoordinateTransport U W φ j hi ha hp Z
variable (ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra)


private theorem on_transport
    (e : TransportedAction.Compact U W φ j hi ha hp Z ht)
    (p : ∀ V : ModuleCat.{0} ℂ, TauCeti.Comodule ℂ B V → Prop)
    (q : HC.{0} R.pair → Prop)
    (h : ∀ X : HC.{0} R.pair, (ABPTV.inCoordinates (P := W) R X).IsIrreducible →
      p X.obj.V (ABPTV.inCoordinates (P := W) R X).coaction → q X)
    (hs : (T).IsIrreducible) (hc : p Z.V (compactSource e)) :
    q ⟨(T), (T).isHC_iff.mpr ht⟩ :=
  h ⟨(T), (T).isHC_iff.mpr ht⟩ hs hc

end Coordinates

/-- On a factor of grading zero the compact parameter fixes the
number of sign coordinates of its inducing character. -/
theorem zeroGradeObject_prescribed_sign {r j : ℕ}
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement)
    (d : Fin r → ℝ) (hd : d = 0)
    (W : Representations.{0} (originalGradedLeviPair r d)) (hW : W.IsHarishChandra)
    (hI : W.IsIrreducible)
    (μ : Fin r → ℤ) (hμ : Antitone μ) (hc : IsCompactParameter μ 0)
    (hline : j ≤ r ∧ μ = centralLineWeight r j)
    (hδ : ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (zeroGradeRealizedCoaction d hd W hW) δ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ)))) :
    HasPrescribedSignQuotient j (zeroGradeObject d hd W hW) :=
  on_transport (originalGradedLeviPair r d) (originalSymplecticCartanPair r).pairCoordinates
    (zeroGradeCoordinateEquiv d hd).toBialgHom
    (zeroGradeLieEquiv d hd).toLieHom (zeroGradePair_inclusion d hd)
    (zeroGradePair_adjoint d hd) (compactCoordinateAlgebraicPointsSeparate r) W
    (zeroGradeModule_harishChandra d hd W hW)
    (zeroGradeObject_compactAction d hd W hW)
    (fun V ρ ↦ ∃ δ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (V := V) ρ δ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ
        (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (HasPrescribedSignQuotient j)
    (fun X ↦ prescribed_sign_of_line hSRV X μ hμ hc hline)
    (zeroGradeModule_irreducible d hd W hI) hδ

end ClassicalFPP.SectionFour
