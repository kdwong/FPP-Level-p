import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourCentralCutCharacter
import ClassicalFPP.SectionFourContentStagesSelectedCharacter
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourZeroFactorInclusion
import ClassicalFPP.SectionFourZeroGradeTransport

/-! The actual central tensor factor of the coarse selected representation. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Qfine" => originalContentParabolic n μ hμ hf
local notation "Q" => centralContentParabolic n μ hμ hc
local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hf
local notation "C" => centralContentBottomLayerCartan n μ hμ hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {X : HarishChandraAction (originalSymplecticCartanPair n) V}

/-- The tensor factor at the central interval of the actual selected
coarse representation, using its original invariant form. -/
abbrev CentralContentSelectedFactors
    (Z : CorrespondingLeviDatum (C) X (ωμ) (α)) :=
  LeviTensorFactors c (ax)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    ((Q).leviPairConjugation (C).realAdjoint) Z.inducing

variable (Z : CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))

/-- The original central factor exists as a genuine tensor factor of
the selected coarse Levi representation. -/
theorem centralContentSelectedFactors_exist
    (b : Z.LeviForm) (hb : b.toForm.Nondegenerate) :
    Nonempty (CentralContentSelectedFactors μ hμ hc Z) :=
  originalAdaptedLevi_factors_exist μ hμ c hc
    (originalContentTransform_adapted n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd) (ax) _ (zeroContentProductAxes_abs_disjoint c) (C).realAdjoint
    Z.inducing Z.irreducible (Z.inducing.admissible Z.harishChandra) b hb

variable (S : CentralContentSelectedFactors μ hμ hc Z)
local notation "Y₀" => zeroGradeHarishChandraAction (c₂) (h₂) S.W S.W_harishChandra
local notation "C₀" => originalLowestPositiveCartan r (centralContentFactorWeight μ)
  (centralContentFactorWeight_antitone μ hμ)

/-- The actual central tensor factor inherits the restriction of the
restored parameter of the ambient fine selected representation. -/
theorem centralContentSelectedFactor_character
    (h23 : Theorem23PacketStagesStatement (P))
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδ : (D).IsLowest X.compactAction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : CorrespondingLeviDatum (Cfine) X (ωμ) (α)) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    (Y₀).HasInfinitesimalCharacter ((C₀).centralCharacter (zeroFactorFullParameter c Ψ)) := by
  intro Ψ
  let ψ : Module.Dual ℂ (Q).C.h :=
    @Sub.sub (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Ψ (Q).rhoU
  have hZ : (Q).HasLeviInfinitesimalCharacter Z.inducing ψ :=
    contentTransform_selected_character_common_ambient n μ hμ hf centralContentValue
      centralContentValue_monotone centralContentValue_odd hc h23 δ hX hδ hweight Zfine Z
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule
    («C» := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    («D» := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra k (c₁) ⊗[ℝ] compactLeviCoordinateAlgebra r (c₂)))
    (compactLeviProductComplexHopfEquiv c (ax)
      (fun i j h ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs h))).toBialgHom.toCoalgHom
    Z.inducing.coaction
  let T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] Z.inducing.V :=
    S.E.toLinearMap.comp (TensorProduct.comm ℂ S.W.V S.Y.V).toLinearMap
  have hT : Function.Injective T := S.E_bijective.1.comp (TensorProduct.comm ℂ S.W.V S.Y.V).injective
  have htmul (v : S.W.V) (w : S.Y.V) : T (v ⊗ₜ[ℂ] w) = S.E (w ⊗ₜ[ℂ] v) := by
    exact congrArg S.E (TensorProduct.comm_tmul (R := ℂ) (M := S.W.V) (N := S.Y.V) v w)
  have hLie (x : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) (v : S.W.V) (w : S.Y.V) :
      T ((Y₀).lieAction x v ⊗ₜ[ℂ] w) =
        Z.inducing.action (zeroFactorProductLieEquiv c (x, 0)) (T (v ⊗ₜ[ℂ] w)) := by
    have he := S.E_lie 0 (zeroGradeLieEquiv (c₂) (h₂) x) w v
    change S.E (S.Y.action 0 w ⊗ₜ[ℂ] v +
      w ⊗ₜ[ℂ] S.W.action (zeroGradeLieEquiv (c₂) (h₂) x) v) =
        Z.inducing.action (contentLeviProductLieJoin c (ax)
          (0, zeroGradeLieEquiv (c₂) (h₂) x)) (S.E (w ⊗ₜ[ℂ] v)) at he
    simpa only [htmul, zeroGradeHarishChandraAction_lieAction (c₂) (h₂) S.W S.W_harishChandra,
      LieHom.comp_apply, LieEquiv.coe_toLieHom, zeroFactorProductLieEquiv_right c x,
      map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add] using he
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : S.Y.V)
  have hχ := centralContentFactor_hasInfinitesimalCharacter μ hμ hc Z.inducing ψ hZ
    (Y₀).lieAction T hT hLie w hw
  have he : ψ + (Q).rhoU = Ψ :=
    sub_add_cancel Ψ (show Module.Dual ℂ (originalNativeFullCartan n) from (Q).rhoU)
  change HasInfinitesimalCharacter (Y₀).lieAction _
  rwa [he] at hχ

/-- A real ambient infinitesimal character supplies the real parameter
required to apply the central inducing assertion to the selected factor. -/
theorem centralContentSelectedFactor_real_character
    (h23 : Theorem23PacketStagesStatement (P))
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδ : (D).IsLowest X.compactAction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : CorrespondingLeviDatum (Cfine) X (ωμ) (α))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hreal : ∀ j, ((originalNativeFullWeightBasis n).repr Λ j).im = 0) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    let ψ₀ := zeroFactorFullParameter c Ψ
    (Y₀).HasInfinitesimalCharacter ((C₀).centralCharacter ψ₀) ∧
      ∀ j, ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0 := by
  intro Ψ ψ₀
  have hfine := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hf
    (Cfine) X hX (ωμ) (α) Zfine Λ hΛ hreal).1
  refine ⟨centralContentSelectedFactor_character μ hμ hf hc Z S h23 δ hX hδ hweight Zfine, ?_⟩
  intro j
  exact (congrArg Complex.im (zeroFactorFullParameter_coordinates c Ψ j)).trans
    (hfine (contentLevelIndex c 0 j))

/-- The actual central tensor factor has a real infinitesimal parameter
whose absolute coordinates satisfy the gap in the ambient spectrum. -/
theorem centralContentSelectedFactor_real_character_gap
    (h23 : Theorem23PacketStagesStatement (P))
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδ : (D).IsLowest X.compactAction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : CorrespondingLeviDatum (Cfine) X (ωμ) (α))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    let ψ₀ := zeroFactorFullParameter c Ψ
    (Y₀).HasInfinitesimalCharacter ((C₀).centralCharacter ψ₀) ∧
      (∀ j, ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0) ∧
      ∀ j, |((originalNativeFullWeightBasis r).repr ψ₀ j).re| ≤ ℓ ∨
        h ≤ |((originalNativeFullWeightBasis r).repr ψ₀ j).re| := by
  intro Ψ ψ₀
  obtain ⟨hχ, hr⟩ := centralContentSelectedFactor_real_character μ hμ hf hc Z S h23
    δ hX hδ hweight Zfine Λ hΛ hreal
  refine ⟨hχ, hr, fun j ↦ ?_⟩
  have hspectrum := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hf
    (Cfine) X hX (ωμ) (α) Zfine Λ hΛ hreal).2
  let b := originalNativeFullWeightBasis n
  let i := contentLevelIndex c 0 j
  have hm : |(b.repr Ψ i).re| ∈ coordinateAbsoluteRealSpectrum b Ψ :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hm' : |(b.repr Ψ i).re| ∈ coordinateAbsoluteRealSpectrum b Λ :=
    (congrArg (fun B : Multiset ℝ ↦ |(b.repr Ψ i).re| ∈ B) hspectrum).mp hm
  unfold coordinateAbsoluteRealSpectrum at hm'
  obtain ⟨idx, _, heq⟩ := Multiset.mem_map.mp hm'
  have hcoord : |((originalNativeFullWeightBasis r).repr ψ₀ j).re| =
      |(b.repr Λ idx).re| :=
    (congrArg (fun z : ℂ ↦ |z.re|) (zeroFactorFullParameter_coordinates c Ψ j)).trans heq.symm
  exact (congrArg (fun t : ℝ ↦ t ≤ ℓ ∨ h ≤ t) hcoord).mpr (hgap idx)

end ClassicalFPP.SectionFour
