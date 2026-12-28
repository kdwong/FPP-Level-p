import ClassicalFPP.ExternalBottomLayerNormalization
import ClassicalFPP.PairHermitianFormDescent
import ClassicalFPP.RationalFirstLevel
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCExternalBottomLayerNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

local notation "J" => Q.rightCohomologicalInduction Q.degree Z.inducing
local notation "S" => Z.realization
local notation "B₀" => LinearMap.range (linearMap
  (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints Z.inducing C.leviPoints))
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint

set_option maxHeartbeats 1800000 in
/-- If an invariant form on the selected source has radical
equal to the kernel of the selected quotient, each calibrated bottom-layer
lift gives a form-preserving embedding into the selected representation. -/
theorem exists_fixedFormBottomLayerSignatures_of_selectedSource_hc
    (b : Z.LeviForm) (H : (S).source.InvariantHermitianForm γ)
    (hrad : ∀ v : (S).source.V, linearMap (S).quotient v = 0 ↔
      ∀ w : (S).source.V, H.toForm v w = 0)
    (hnd : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      (b.toForm.domRestrict₁₂ (τ.isotypic Z.inducing.coaction)
        (τ.isotypic Z.inducing.coaction)).Nondegenerate)
    (hweights : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ))
    (hlift : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
      ∃ f : τ.isotypic Z.inducing.coaction →ₗ[ℂ] (S).source.V,
        (∀ v, linearMap (S).inclusion (f v) ∈ B₀) ∧
        (∀ v, linearMap (S).quotient (f v) ∈ σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) ∧
        ∀ v w, H.toForm (f v) (f w) =
          b.toForm (v : Z.inducing.V) (w : Z.inducing.V)) :
    ∃ H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X, H₀.Nondegenerate ∧
      Z.HCHasFixedFormBottomLayerSignatures H₀ b := by
  obtain ⟨G, hG, hGnd⟩ := H.exists_descendedForm (S).quotient
    (S).surjective (fun v ↦ (hrad v).mp)
  let H₀ := ABPTV.InvariantHermitianForm.ofPairForm X C.realAdjoint G
  refine ⟨H₀, hGnd (fun v ↦ (hrad v).mpr), 1, one_ne_zero, ?_⟩
  intro τ Δ hτ hξ hdom
  have liftForm (σ : CompactType A₀) (hσ : D.IsHighestWeight σ (μ + Δ)) :
      ∃ e : BottomLayerFormEmbedding b.toForm H₀.toForm 1
          (τ.isotypic Z.inducing.coaction) (σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction),
        ∀ v, (e.map v : X.obj.V) ∈ (S).bottomLayerImage C.ambientPoints C.leviPoints := by
    obtain ⟨f, him, hσim, hform⟩ := hlift τ Δ hτ hξ hdom σ hσ
    let k := (linearMap (S).quotient).comp f
    let j := k.codRestrict _ hσim
    have he (v w : τ.isotypic Z.inducing.coaction) :
        H₀.toForm (k v) (k w) = b.toForm (v : Z.inducing.V) (w : Z.inducing.V) :=
      (hG (f v) (f w)).trans (hform v w)
    have hj : Function.Injective j := by
      intro v w h
      apply sub_eq_zero.mp
      apply (hnd τ Δ hτ hξ hdom).1
      intro x
      have hzero : k (v - w) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      change b.toForm ((v - w : τ.isotypic Z.inducing.coaction) : Z.inducing.V)
        (x : Z.inducing.V) = 0
      rw [← he, hzero, map_zero, LinearMap.zero_apply]
    refine ⟨⟨j, hj, fun v w ↦ ?_⟩, fun v ↦ ?_⟩
    · change H₀.toForm (k v) (k w) = ((1 : ℝ) : ℂ) *
        b.toForm (v : Z.inducing.V) (w : Z.inducing.V)
      simpa only [Complex.ofReal_one, one_mul] using he v w
    · exact ⟨f v, him v, rfl⟩
  obtain ⟨σ, hσ⟩ := hweights τ Δ hτ hξ hdom
  obtain ⟨j, _⟩ := liftForm σ hσ
  refine ⟨⟨σ, hσ, ?_⟩, liftForm⟩
  let _ := τ.action
  let _ := Z.inducing.coaction
  obtain ⟨f, hf⟩ := hτ
  obtain ⟨t, ht⟩ : ∃ t : Fin τ.dim → ℂ, f t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hm : f t ∈ τ.isotypic Z.inducing.coaction :=
    le_iSup (fun F : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) Z.inducing.V ↦
      LinearMap.range F.toLinearMap) f ⟨t, rfl⟩
  let v : τ.isotypic Z.inducing.coaction := ⟨f t, hm⟩
  have hv : (j.map v : X.obj.V) ≠ 0 := fun h ↦
    ht (congrArg Subtype.val (j.injective ((Subtype.ext h).trans j.map.map_zero.symm)))
  by_contra h
  exact hv (by
    simpa only [σ.isotypic_eq_bot_of_absent (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction h, Submodule.mem_bot] using
      (j.map v).property)

set_option maxHeartbeats 1800000 in
/-- If the restriction of the induced form to the selected source has radical
equal to the kernel of the selected quotient, each calibrated bottom-layer
lift gives a form-preserving embedding into the selected representation. -/
theorem exists_fixedFormBottomLayerSignatures_of_selectedQuotient_hc
    (b : Z.LeviForm) (H : (J).InvariantHermitianForm γ)
    (hrad : ∀ v : (S).source.V, linearMap (S).quotient v = 0 ↔
      ∀ w : (S).source.V, H.toForm (linearMap (S).inclusion v) (linearMap (S).inclusion w) = 0)
    (hnd : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      (b.toForm.domRestrict₁₂ (τ.isotypic Z.inducing.coaction)
        (τ.isotypic Z.inducing.coaction)).Nondegenerate)
    (hweights : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ))
    (hlift : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
      ∃ f : τ.isotypic Z.inducing.coaction →ₗ[ℂ] (S).source.V,
        (∀ v, linearMap (S).inclusion (f v) ∈ B₀) ∧
        (∀ v, linearMap (S).quotient (f v) ∈ σ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) ∧
        ∀ v w, H.toForm (linearMap (S).inclusion (f v)) (linearMap (S).inclusion (f w)) =
          b.toForm (v : Z.inducing.V) (w : Z.inducing.V)) :
    ∃ H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X, H₀.Nondegenerate ∧
      Z.HCHasFixedFormBottomLayerSignatures H₀ b := by
  exact Z.exists_fixedFormBottomLayerSignatures_of_selectedSource_hc b
    (H.pullback (S).inclusion) hrad hnd hweights hlift


end ClassicalFPP.ABPTV.CorrespondingLeviDatum
