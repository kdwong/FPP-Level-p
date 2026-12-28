import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.GoodRangeCohomologicalHermitian
import ClassicalFPP.RealPointHermitianPairForm
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCRealPointHermitianPairForm

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
  {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

/-- The bottom-layer signature comparison relative to one fixed inducing
form, with one scalar for all eligible shifts. -/
def HCHasReferenceBottomLayerSignatures (b₀ : Z.LeviForm) : Prop :=
  ∀ (H : ABPTV.InvariantHermitianForm (P := P) ρX X), H.Nondegenerate →
    ∃ c₀ : ℝ, c₀ ≠ 0 ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
        C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧ σ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          ∃ e : BottomLayerFormEmbedding b₀.toForm H.toForm c₀
            (τ.isotypic Z.inducing.coaction) (σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
            ∀ v, (e.map v : X.obj.V) ∈
              Z.realization.bottomLayerImage C.ambientPoints C.leviPoints

/-- The simultaneous signature comparison for one prescribed pair of
nondegenerate invariant forms. -/
def HCHasFixedFormBottomLayerSignatures
    (H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X) (b₀ : Z.LeviForm) : Prop :=
  ∃ c₀ : ℝ, c₀ ≠ 0 ∧
    ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧ σ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) ∧
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
        ∃ e : BottomLayerFormEmbedding b₀.toForm H₀.toForm c₀
          (τ.isotypic Z.inducing.coaction) (σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
          ∀ v, (e.map v : X.obj.V) ∈
            Z.realization.bottomLayerImage C.ambientPoints C.leviPoints

variable {κ : Type u} [DecidableEq κ]
  (D₀ : κ → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD₀ : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
  (hD₀fin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
  (k₀ : κ) (hk₀ : (D₀ k₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))

include D₀ hD₀ hD₀fin k₀ hk₀ in
/-- Algebraic uniqueness of the ambient form reduces the comparison to one
fixed nondegenerate ambient form. -/
theorem hasReferenceBottomLayerSignatures_of_fixed_hc
    (hsep : RationalComodule.SeparatingPointFamily
      (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X) (hH₀ : H₀.Nondegenerate)
    (b₀ : Z.LeviForm) (hfixed : Z.HCHasFixedFormBottomLayerSignatures H₀ b₀) :
    Z.HCHasReferenceBottomLayerSignatures b₀ := by
  intro H hH
  have hHne : H.toForm ≠ 0 := by
    letI : Nontrivial X.obj.V := hX.1
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  obtain ⟨r, hr, hHr⟩ :=
    ABPTV.InvariantHermitianForm.scalar_of_finiteMultiplicity X C.realAdjoint hsep
      D₀ hD₀ hD₀fin k₀ hk₀ hX H₀ H hH₀ hHne
  obtain ⟨c₀, hc₀, hsig⟩ := hfixed
  refine ⟨r * c₀, mul_ne_zero hr hc₀, ?_⟩
  intro τ Δ hτ hξ hdom
  obtain ⟨hocc, hemb⟩ := hsig τ Δ hτ hξ hdom
  refine ⟨hocc, ?_⟩
  intro σ hσ
  obtain ⟨e₀, himage⟩ := hemb σ hσ
  refine ⟨⟨e₀.map, e₀.injective, ?_⟩, himage⟩
  intro v w
  calc
    H.toForm (e₀.map v : X.obj.V) (e₀.map w : X.obj.V) =
        (r : ℂ) * H₀.toForm (e₀.map v : X.obj.V) (e₀.map w : X.obj.V) := by
      rw [hHr]
      simp only [LinearMap.smul_apply, smul_eq_mul]
    _ = (r * c₀ : ℝ) * b₀.toForm (v : Z.inducing.V) (w : Z.inducing.V) := by
      rw [e₀.form_eq, Complex.ofReal_mul, mul_assoc]

variable {ι : Type u} [DecidableEq ι]
  (S : ι → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (S i₀).toSubmodule = ℂ ∙ (1 : B))

include S hS hSfin i₀ h₀ in
/-- Algebraic uniqueness of the inducing form reduces the simultaneous
signature comparison to one nondegenerate reference form. -/
theorem hasBottomLayerSignatures_of_reference_hc
    (b₀ : Z.LeviForm) (hb₀ : b₀.toForm.Nondegenerate)
    (hbase : Z.HCHasReferenceBottomLayerSignatures b₀) :
    Z.HasBottomLayerSignatures := by
  intro H b hH hb
  have hbne : b.toForm ≠ 0 := by
    letI : Nontrivial Z.inducing.V := Z.irreducible.1
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : Z.inducing.V)
    apply hv
    apply hb.1 v
    intro w
    simp [hz]
  obtain ⟨r, hr, hbr⟩ :=
    Q.leviInvariantHermitianForm_scalar_of_isHarishChandra C.realAdjoint
      C.leviPoints S hS hSfin i₀ h₀ Z.inducing b₀ hb₀
      Z.harishChandra Z.irreducible b hbne
  obtain ⟨c₀, hc₀, hsig⟩ := hbase H hH
  refine ⟨c₀ * r⁻¹, mul_ne_zero hc₀ (inv_ne_zero hr), ?_⟩
  intro τ Δ hτ hξ hdom
  obtain ⟨hocc, hemb⟩ := hsig τ Δ hτ hξ hdom
  refine ⟨hocc, ?_⟩
  intro σ hσ
  obtain ⟨e₀, himage⟩ := hemb σ hσ
  refine ⟨⟨e₀.map, e₀.injective, ?_⟩, himage⟩
  intro v w
  have hscale : (((c₀ * r⁻¹ : ℝ) : ℂ) * (r : ℂ)) = (c₀ : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀]
    · exact mul_one _
    · exact_mod_cast hr
  calc
    H.toForm (e₀.map v : X.obj.V) (e₀.map w : X.obj.V) =
        (c₀ : ℂ) * b₀.toForm (v : Z.inducing.V) (w : Z.inducing.V) := e₀.form_eq v w
    _ = ((c₀ * r⁻¹ : ℝ) : ℂ) * b.toForm (v : Z.inducing.V) (w : Z.inducing.V) := by
      rw [hbr]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, hscale]

include S hS hSfin i₀ h₀ D₀ hD₀ hD₀fin k₀ hk₀ in
/-- One simultaneous comparison for a fixed pair of forms yields the exact
signature clause of Theorem 2.3 for every pair of nondegenerate forms. -/
theorem hasBottomLayerSignatures_of_fixed_hc
    (hsep : RationalComodule.SeparatingPointFamily
      (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X) (hH₀ : H₀.Nondegenerate)
    (b₀ : Z.LeviForm) (hb₀ : b₀.toForm.Nondegenerate)
    (hfixed : Z.HCHasFixedFormBottomLayerSignatures H₀ b₀) :
    Z.HasBottomLayerSignatures :=
  Z.hasBottomLayerSignatures_of_reference_hc S hS hSfin i₀ h₀ b₀ hb₀
    (Z.hasReferenceBottomLayerSignatures_of_fixed_hc D₀ hD₀ hD₀fin k₀ hk₀
      hsep hX H₀ hH₀ b₀ hfixed)

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
