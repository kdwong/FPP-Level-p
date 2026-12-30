import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCRealPointHermitianPairForm
import ClassicalFPP.RightBottomLayerHighestWeightIsometry
import ClassicalFPP.ExternalBottomLayerNormalization
import ClassicalFPP.SectionFourReductiveProductWitness

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  {C : BottomLayerCartan d Q} {X : Langlands.HarishChandra.HC.{0} ρX.pair} {μ lambdaA : C.Weight}
  (Z : CorrespondingLeviDatum C X μ lambdaA)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  [EnoughProjectives (Representations.{0} Q.ambientPair)]
  [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair C.ambientPoints C.leviPoints))]
  [EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup C.ambientPoints))]

local notation "I" => Q.rightCohomologicalInduction Q.degree Z.inducing
local notation "BL" => LinearMap.range (linearMap
  (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints Z.inducing C.leviPoints))
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint

private theorem exists_ne_zero_of_levi_occurs (τ : LeviCompactType B)
    (hτ : τ.Occurs Z.inducing.coaction) : ∃ v : τ.isotypic Z.inducing.coaction, v ≠ 0 := by
  let _ := τ.action
  let _ := Z.inducing.coaction
  obtain ⟨f, hf⟩ := hτ
  obtain ⟨t, ht⟩ : ∃ t : Fin τ.dim → ℂ, f t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hm : f t ∈ τ.isotypic Z.inducing.coaction := by
    apply le_iSup (fun F : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) Z.inducing.V ↦
      LinearMap.range F.toLinearMap) f
    exact ⟨t, rfl⟩
  exact ⟨⟨f t, hm⟩, fun h ↦ ht (congrArg Subtype.val h)⟩

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- The simultaneous signature conclusion holds when the selected
constituent identifies with the induction, the bottom-layer images
correspond, and the eligible shifted highest weights are realized by
ambient compact types. -/
theorem hasBottomLayerSignatures_of_induced_realization_of_nondegenerate_lowest
    [IsIso (Q.normalizedOppositeToCoinduced Z.inducing)]
    (hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ (I))
    (himage : (BL).map (linearMap e.inv) ≤
      Z.realization.bottomLayerImage C.ambientPoints C.leviPoints)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (δ₀ : CompactType A₀) (hδ₀ : d.IsHighestWeight δ₀ μ)
    (href : ∀ δ : CompactType A₀,
      ∃ p : (P.compactTypeGKModule C.ambientPoints δ).InvariantHermitianForm
          (P.compactLiePairConjugation C.ambientPoints C.realAdjoint),
        ∀ v : (P.compactTypeGKModule C.ambientPoints δ).V, v ≠ 0 → 0 < (p.toForm v v).re)
    (hlowest : ∀ b : Z.LeviForm, b.toForm.Nondegenerate →
      (b.toForm.domRestrict₁₂ (Z.lowestType.isotypic Z.inducing.coaction)
        (Z.lowestType.isotypic Z.inducing.coaction)).Nondegenerate)
    (hweights : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∃ σ : CompactType A₀, d.IsHighestWeight σ (μ + Δ)) :
    Z.HasBottomLayerSignatures := by
  intro G b hG hb
  obtain ⟨H, hH⟩ := Q.exists_rightBottomLayer_highestWeight_isometry
    D hD hDfin S hS hSfin C.ambientPoints C.leviPoints i₀ h₀ j₀ hj₀ Z.inducing C.realAdjoint
    b C φ hb href
  let H₀ := ABPTV.InvariantHermitianForm.ofPairForm X C.realAdjoint (H.pullback e.hom)
  have he (v : (I).V) : linearMap e.hom (linearMap e.inv v) = v := by
    have h := LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) v
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] using h
  have hH₀ (v w : (I).V) :
      H₀.toForm (linearMap e.inv v) (linearMap e.inv w) = H.toForm v w := by
    change H.toForm (linearMap e.hom (linearMap e.inv v))
      (linearMap e.hom (linearMap e.inv w)) = H.toForm v w
    exact congrArg₂ (fun x y ↦ H.toForm x y) (he v) (he w)
  have hne : H₀.toForm ≠ 0 := by
    obtain ⟨j, _, _, hj⟩ := hH δ₀ Z.lowestType μ Z.lowestWeight hδ₀ Z.lowest.2.1 Z.weight_shift
    have hnd := hlowest b hb
    obtain ⟨u, hu⟩ := Z.exists_ne_zero_of_levi_occurs Z.lowestType Z.lowest.1
    intro hzero
    apply hu
    apply hnd.1 u
    intro v
    change b.toForm (u : Z.inducing.V) (v : Z.inducing.V) = 0
    calc
      _ = H.toForm (j u : (I).V) (j v : (I).V) := (hj u v).symm
      _ = H₀.toForm (linearMap e.inv (j u : (I).V)) (linearMap e.inv (j v : (I).V)) :=
        (hH₀ _ _).symm
      _ = 0 := by rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
  obtain ⟨r, hr, hscale⟩ := ABPTV.InvariantHermitianForm.scalar_of_finiteMultiplicity
    X C.realAdjoint hsep D hD hDfin i₀ h₀ hX G H₀ hG hne
  refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
  intro τ Δ hτ hξ hdom
  have hshift : μ + Δ = (Z.lowestWeight + Δ) + C.noncompactShift := by
    calc
      _ = (Z.lowestWeight + C.noncompactShift) + Δ :=
        congrArg (fun a : C.Weight ↦ a + Δ) Z.weight_shift
      _ = _ := by abel
  have hσ (σ : CompactType A₀) (hσ : d.IsHighestWeight σ (μ + Δ)) :
      ∃ f : BottomLayerFormEmbedding b.toForm G.toForm r⁻¹
          (τ.isotypic Z.inducing.coaction) (σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
        ∀ v, (f.map v : X.obj.V) ∈ Z.realization.bottomLayerImage C.ambientPoints C.leviPoints := by
    obtain ⟨j, hj, hbottom, hform⟩ := hH σ τ (μ + Δ) (Z.lowestWeight + Δ) hσ hξ hshift
    let k := (linearMap e.inv).comp ((σ.isotypic (I).coaction).subtype.comp j)
    have hk (v : τ.isotypic Z.inducing.coaction) : k v ∈ σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction :=
      SectionFour.rationalCompactType_isotypic_map_le (I).coaction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
        (toComoduleHom (morphism_intertwines e.inv)) σ ⟨j v, (j v).property, rfl⟩
    let f := k.codRestrict _ hk
    have hf : Function.Injective f := by
      intro v w h
      exact hj (Subtype.ext (injective_of_mono e.inv (congrArg Subtype.val h)))
    refine ⟨⟨f, hf, ?_⟩, fun v ↦ himage ⟨(j v : (I).V), hbottom v, rfl⟩⟩
    intro v w
    have hs : H₀.toForm (k v) (k w) = (r : ℂ) * G.toForm (k v) (k w) := by
      rw [hscale]
      simp only [LinearMap.smul_apply, smul_eq_mul]
    have hvw : H₀.toForm (k v) (k w) = b.toForm (v : Z.inducing.V) (w : Z.inducing.V) :=
      (hH₀ (j v : (I).V) (j w : (I).V)).trans (hform v w)
    change G.toForm (k v) (k w) = ((r⁻¹ : ℝ) : ℂ) * b.toForm (v : Z.inducing.V) (w : Z.inducing.V)
    rw [← hvw, hs, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast hr
  obtain ⟨σ, hσ'⟩ := hweights τ Δ hτ hξ hdom
  obtain ⟨f, _⟩ := hσ σ hσ'
  obtain ⟨v, hv⟩ := Z.exists_ne_zero_of_levi_occurs τ hτ
  have hfv : (f.map v : X.obj.V) ≠ 0 := fun h ↦ hv (f.injective ((Subtype.ext h).trans f.map.map_zero.symm))
  exact ⟨⟨σ, hσ', SectionFour.rationalCompactType_occurs_of_isotypic_ne_zero
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction σ (f.map v).property hfv⟩, hσ⟩

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
