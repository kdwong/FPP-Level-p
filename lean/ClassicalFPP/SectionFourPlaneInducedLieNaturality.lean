import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneInductionCoefficientEquiv
import ClassicalFPP.CompactInducedLieAction
import ClassicalFPP.SectionFourPlaneOriginalCompactInduction
import ClassicalFPP.SectionFourPlaneOriginalActions
import ClassicalFPP.SectionFourPlaneSignedHarishChandra
import ClassicalFPP.RetainedParabolicInducedMaps

/-!
# Naturality of the actual plane-and-line induced Lie action

The pointwise equivalence of compact induction respects the ambient Lie
action whenever its coefficient equivalence respects the plane Lie action.
The defining compact covariance and parabolic evaluation identify the
induced action uniquely.
-/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.CompactSections
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G" => Matrix.GeneralLinearGroup (Fin 3) ℝ
local notation "P" => planeRealParabolicGroup
local notation "K" => planeOriginalCompactSubgroup
local notation "C" => planeOriginalCompactIntersection
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

private abbrev planeCompactInclusion : C →* K :=
  Subgroup.inclusion (show C ≤ K from inf_le_right)

/-- The actual induced action is specified by compact covariance, compact
differentiation, and the normalized parabolic evaluation. -/
structure IsPlaneOriginalNormalizedInducedAction
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ) (x t : ℂ)
    (Γ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆
      Module.End ℂ (planeOriginalCompactInducedSpace
        (planeSignedFibreRepresentation ρ m))) : Prop where
  covariant : ∀ u X f,
    (planeOriginalCompactInduction (planeSignedFibreRepresentation ρ m)).toRepresentation u
        (Γ X f) =
      Γ (complexifiedGroupAdjoint (I := Iₘ)
        planeOriginalCompactSubgroup.subtype u X)
        ((planeOriginalCompactInduction (planeSignedFibreRepresentation ρ m)).toRepresentation u f)
  compact : ∀ Z : GroupLieAlgebra Iₖ K,
    Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
      planeOriginalCompactSubgroup.subtype Z) =
      smoothLocallyFiniteDifferential
        (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ)
          (coind planeCompactInclusion
            ((planeSignedFibreRepresentation ρ m).comp planeOriginalCompactPlaneProjection))) Z
  evaluation : ∀ Y : GroupLieAlgebra Iₚ P,
      ∀ f : planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m),
    (Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
      planeRealParabolicGroup.subtype Y) f).val.val 1 =
      planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] Y) (f.val.val 1)

/-- Equivalence of plane coefficients transports both parameter-dependent
normalized ambient Lie actions on the actual compact realization. -/
theorem planeOriginalNormalizedInducedAction_natural
    {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E]
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hσ : ∀ X v, a (σ X v) = ψ X (a v))
    (m : ℕ) (x t : ℂ)
    (Γρ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆
      Module.End ℂ (planeOriginalCompactInducedSpace
        (planeSignedFibreRepresentation ρ m)))
    (Γτ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆
      Module.End ℂ (planeOriginalCompactInducedSpace
        (planeSignedFibreRepresentation τ m)))
    (hρ : IsPlaneOriginalNormalizedInducedAction ρ σ m x t Γρ)
    (hτ : IsPlaneOriginalNormalizedInducedAction τ ψ m x t Γτ) :
    ∀ X f,
      (planeOriginalInductionCoefficientEquiv a m)
          (Γρ X f) =
        Γτ X ((planeOriginalInductionCoefficientEquiv a m) f) := by
  let b := planeSignedFibreEquiv a m
  let c : Representation.Equiv
      ((planeSignedFibreRepresentation ρ m).comp planeOriginalCompactPlaneProjection)
      ((planeSignedFibreRepresentation τ m).comp planeOriginalCompactPlaneProjection) :=
    Representation.Equiv.mk b.toLinearEquiv (by
      intro g
      exact b.isIntertwining' (planeOriginalCompactPlaneProjection g))
  have hδ (Y : GroupLieAlgebra Iₚ P) (v : D) :
      c (planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] Y) v) =
        planeOriginalInducingAction ψ x t (1 ⊗ₜ[ℝ] Y) (c v) := by
    exact normalizedParabolicInducingLieAction_intertwines_real
      planeOriginalLeviProjection planeOriginalLeviProjection_smooth
      (planeNormalizedCharacter x t) (planeNormalizedCharacter_smooth x t)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)
      (ψ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)
      a.toLinearEquiv.toLinearMap (fun X v => hσ (generalLinearMatrixLieEquiv X) v) Y v
  have h := parabolicCompactInduction_coindMap_intertwines
    (I := Iₖ) planeCompactInclusion
    (complexifiedGroupAdjoint (I := Iₘ) planeOriginalCompactSubgroup.subtype)
    (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
      planeRealParabolicGroup.subtype).toLinearMap
    (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
      planeOriginalCompactSubgroup.subtype).toLinearMap
    planeOriginalParabolicCompact_tangent_sum
    (planeOriginalInducingAction σ x t).toLinearMap
    (planeOriginalInducingAction ψ x t).toLinearMap
    Γρ.toLinearMap Γτ.toLinearMap
    hρ.covariant hτ.covariant hρ.compact hτ.compact hρ.evaluation hτ.evaluation
    c.toIntertwiningMap hδ
  intro X f
  exact h X f

/-- The normalized action used for the plane transition satisfies the
intrinsic compact-induction characterization. -/
theorem planeNormalizedOriginalAction_isPlane
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (x t : ℂ) :
    IsPlaneOriginalNormalizedInducedAction ρ σ m x t
      (planeNormalizedOriginalAction (planeSignedFibreRepresentation ρ m) σ h x t) := by
  let ρm := planeSignedFibreRepresentation ρ m
  let Γ := planeNormalizedOriginalAction ρm σ h x t
  have he : planeCompactGeneralLinear.comp
      planeOriginalCompactEquiv.symm.toMonoidHom =
      planeOriginalCompactSubgroup.subtype := by
    apply MonoidHom.ext
    intro k
    have hk := congrArg Subtype.val (planeOriginalCompactEquiv.apply_symm_apply k)
    change planeCompactGeneralLinear (planeOriginalCompactEquiv.symm k) =
      (k : G)
    simpa only [planeOriginalCompactEquiv_val] using hk
  constructor
  · intro k X f
    have hc := planeNormalizedOriginalAction_covariant ρm σ h x t
      (planeOriginalCompactEquiv.symm k) X f
    change (planeOriginalCompactInduction ρm).toRepresentation k (Γ X f) =
      Γ (complexifiedGroupAdjoint (I := Iₘ)
        planeOriginalCompactSubgroup.subtype k X)
        ((planeOriginalCompactInduction ρm).toRepresentation k f)
    have hpoint := DFunLike.congr_fun he k
    change planeCompactGeneralLinear (planeOriginalCompactEquiv.symm k) =
      planeOriginalCompactSubgroup.subtype k at hpoint
    have hπ (w : planeOriginalCompactInducedSpace ρm) :
        planeOriginalSpecialOrthogonalInduction ρm
            (planeOriginalCompactEquiv.symm k) w =
          (planeOriginalCompactInduction ρm).toRepresentation k w := by
      change (planeOriginalCompactInduction ρm).toRepresentation
        (planeOriginalCompactEquiv (planeOriginalCompactEquiv.symm k)) w = _
      rw [planeOriginalCompactEquiv.apply_symm_apply]
    have hAdj :
        complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear
            (planeOriginalCompactEquiv.symm k) X =
          complexifiedGroupAdjoint (I := Iₘ)
            planeOriginalCompactSubgroup.subtype k X := by
      change TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
          (LieGroups.lieAdjoint (I := Iₘ)
            (planeCompactGeneralLinear (planeOriginalCompactEquiv.symm k))).toLinearMap X =
        TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
          (LieGroups.lieAdjoint (I := Iₘ)
            (planeOriginalCompactSubgroup.subtype k)).toLinearMap X
      rw [hpoint]
    calc
      _ = planeOriginalSpecialOrthogonalInduction ρm
            (planeOriginalCompactEquiv.symm k) (Γ X f) :=
        (hπ _).symm
      _ = Γ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear
            (planeOriginalCompactEquiv.symm k) X)
            (planeOriginalSpecialOrthogonalInduction ρm
              (planeOriginalCompactEquiv.symm k) f) := hc
      _ = _ := by rw [hAdj, hπ]
  · intro Z
    let Y := LieGroups.homLieDifferential (I := Iₖ) (J := Iₖ)
      planeOriginalCompactEquiv.symm.toMonoidHom Z
    have hcomp := LieGroups.homLieDifferential_comp
      planeOriginalCompactEquiv.symm.toMonoidHom planeCompactGeneralLinear
      planeOriginalCompactEquiv_symm_smooth planeCompactGeneralLinear_smooth
    rw [he] at hcomp
    have hZ :
        LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeOriginalCompactSubgroup.subtype Z =
        LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeCompactGeneralLinear Y := by
      exact congrArg (fun f => f Z) hcomp
    have hdiff := smoothLocallyFiniteDifferential_comp_hom (I := Iₖ) (J := Iₖ)
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ)
        (coind planeCompactInclusion
          (ρm.comp planeOriginalCompactPlaneProjection)))
      planeOriginalCompactEquiv.toMonoidHom
      planeOriginalCompactEquiv_smooth Y
    have hinv :
        LieGroups.homLieDifferential (I := Iₖ) (J := Iₖ)
          planeOriginalCompactEquiv.toMonoidHom Y = Z := by
      have hc := LieGroups.homLieDifferential_comp
        planeOriginalCompactEquiv.symm.toMonoidHom
        planeOriginalCompactEquiv.toMonoidHom
        planeOriginalCompactEquiv_symm_smooth
        planeOriginalCompactEquiv_smooth
      have hid : planeOriginalCompactEquiv.toMonoidHom.comp
          planeOriginalCompactEquiv.symm.toMonoidHom = MonoidHom.id K := by
        apply MonoidHom.ext
        intro k
        exact planeOriginalCompactEquiv.apply_symm_apply k
      rw [hid] at hc
      simpa only [LieGroups.homLieDifferential_id,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
        using (DFunLike.congr_fun hc Z).symm
    have hΓ := planeNormalizedOriginalAction_compact ρm σ h x t Y
    calc
      _ = Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
          (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear Y) :=
        congrArg (fun W => Γ (1 ⊗ₜ[ℝ] W)) hZ
      _ = _ := by
        rw [← hinv]
        exact hΓ.trans hdiff
  · intro Y f
    exact planeNormalizedOriginalAction_evaluation ρm σ h x t Y f

/-- The pointwise coefficient equivalence intertwines the particular
normalized plane-and-line actions at every pair of split parameters. -/
theorem planeNormalizedOriginalAction_natural
    {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E]
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hσ : ∀ X v, a (σ X v) = ψ X (a v))
    (m : ℕ)
    (hρ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (hτ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation τ m)
      (ψ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) :
    ∀ x t X f,
      (planeOriginalInductionCoefficientEquiv a m)
          (planeNormalizedOriginalAction (planeSignedFibreRepresentation ρ m)
            σ hρ x t X f) =
        planeNormalizedOriginalAction (planeSignedFibreRepresentation τ m)
          ψ hτ x t X ((planeOriginalInductionCoefficientEquiv a m) f) := by
  intro x t X f
  exact planeOriginalNormalizedInducedAction_natural a σ ψ hσ m x t
    (planeNormalizedOriginalAction (planeSignedFibreRepresentation ρ m) σ hρ x t)
    (planeNormalizedOriginalAction (planeSignedFibreRepresentation τ m) ψ hτ x t)
    (planeNormalizedOriginalAction_isPlane ρ σ m hρ x t)
    (planeNormalizedOriginalAction_isPlane τ ψ m hτ x t) X f

/-- The same coefficient equivalence respects both matrix actions which
occur in the normalized Knapp--Stein intertwining relation. -/
theorem planeNormalizedAndOppositeMatrixAction_natural
    {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E]
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hσ : ∀ X v, a (σ X v) = ψ X (a v))
    (m : ℕ)
    (hρ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (hτ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation τ m)
      (ψ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) :
    (∀ x t (Y : Matrix (Fin 3) (Fin 3) ℂ) f,
      (planeOriginalInductionCoefficientEquiv a m)
        (planeNormalizedMatrixAction (planeSignedFibreRepresentation ρ m)
          σ hρ x t Y f) =
      planeNormalizedMatrixAction (planeSignedFibreRepresentation τ m)
        ψ hτ x t Y ((planeOriginalInductionCoefficientEquiv a m) f)) ∧
    (∀ x t (Y : Matrix (Fin 3) (Fin 3) ℂ) f,
      (planeOriginalInductionCoefficientEquiv a m)
        (planeOppositeNormalizedMatrixAction (planeSignedFibreRepresentation ρ m)
          σ hρ x t Y f) =
      planeOppositeNormalizedMatrixAction (planeSignedFibreRepresentation τ m)
        ψ hτ x t Y ((planeOriginalInductionCoefficientEquiv a m) f)) := by
  constructor
  · intro x t Y f
    exact planeNormalizedOriginalAction_natural a σ ψ hσ m hρ hτ
      x t ((generalLinearMatrixLieEquiv (I := Fin 3)).symm Y) f
  · intro x t Y f
    let σ' := σ.comp (negativeTransposeLieEquiv 2).toLieHom
    let ψ' := ψ.comp (negativeTransposeLieEquiv 2).toLieHom
    have hσ' : ∀ X v, a (σ' X v) = ψ' X (a v) := by
      intro X v
      exact hσ (negativeTransposeLieEquiv 2 X) v
    change (planeOriginalInductionCoefficientEquiv a m)
        (planeOriginalMatrixAction
          (planeContragredientAction
            (planeNormalizedOriginalAction (planeSignedFibreRepresentation ρ m)
              σ' (planeOriginalCompactCompatibility_contragredient
                (planeSignedFibreRepresentation ρ m) σ hρ) (-x) (-t))) Y f) =
      planeOriginalMatrixAction
        (planeContragredientAction
          (planeNormalizedOriginalAction (planeSignedFibreRepresentation τ m)
            ψ' (planeOriginalCompactCompatibility_contragredient
              (planeSignedFibreRepresentation τ m) ψ hτ) (-x) (-t))) Y
        ((planeOriginalInductionCoefficientEquiv a m) f)
    rw [planeContragredientAction_matrix, planeContragredientAction_matrix]
    exact planeNormalizedOriginalAction_natural a σ' ψ' hσ' m
      (planeOriginalCompactCompatibility_contragredient
        (planeSignedFibreRepresentation ρ m) σ hρ)
      (planeOriginalCompactCompatibility_contragredient
        (planeSignedFibreRepresentation τ m) ψ hτ)
      (-x) (-t)
      ((generalLinearMatrixLieEquiv (I := Fin 3)).symm
        (negativeTransposeLieEquiv 3 Y)) f

/-- The equivalence between an arbitrary original plane discrete series and
the two-string realization is fixed before the split parameters. For every
pair of parameters, it intertwines the corresponding actual normalized
ambient Lie actions on the original compact inductions. -/
theorem exists_planeOriginalInducedLieEquiv_of_lowest_circle
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k)
    (m : ℕ) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let ρ₀ := planeDiscreteCompactAction k (by omega : 0 < k)
    let σ₀ := planeUntwistedAction (D := planeDiscreteCarrier)
    let σ := planeUntwistedAction (D := D)
    letI : AddCommGroup (planeOriginalCompactInducedSpace
        (planeSignedFibreRepresentation ρ₀ m)) :=
      planeOriginalCompactInducedAddCommGroup _
    letI : AddCommGroup (planeOriginalCompactInducedSpace
        (planeSignedFibreRepresentation ρ m)) :=
      planeOriginalCompactInducedAddCommGroup _
    ∃ a : Representation.Equiv
      (planeOriginalCompactInduction (planeSignedFibreRepresentation ρ₀ m)).toRepresentation
      (planeOriginalCompactInduction (planeSignedFibreRepresentation ρ m)).toRepresentation,
      ∀ x t : ℂ,
        ∃ Γ₀ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆
          Module.End ℂ (planeOriginalCompactInducedSpace
            (planeSignedFibreRepresentation ρ₀ m)),
        ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆
          Module.End ℂ (planeOriginalCompactInducedSpace
            (planeSignedFibreRepresentation ρ m)),
          IsPlaneOriginalNormalizedInducedAction ρ₀ σ₀ m x t Γ₀ ∧
          IsPlaneOriginalNormalizedInducedAction ρ σ m x t Γ ∧
          ∀ X f, a (Γ₀ X f) = Γ X (a f) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ₀ := planeDiscreteCompactAction k (by omega : 0 < k)
  let σ₀ := planeUntwistedAction (D := planeDiscreteCarrier)
  let σ := planeUntwistedAction (D := D)
  letI : AddCommGroup (planeOriginalCompactInducedSpace
      (planeSignedFibreRepresentation ρ₀ m)) :=
    planeOriginalCompactInducedAddCommGroup _
  letI : AddCommGroup (planeOriginalCompactInducedSpace
      (planeSignedFibreRepresentation ρ m)) :=
    planeOriginalCompactInducedAddCommGroup _
  obtain ⟨e, he⟩ := exists_planeDiscreteGroupLieEquiv_of_lowest_circle ρ h k hk hlow
  let a₀ : Representation.Equiv ρ₀ ρ :=
    Representation.Equiv.mk e.toLinearEquiv (by
      intro g
      apply LinearMap.ext
      intro v
      exact he g v)
  have hσ (X : Matrix (Fin 2) (Fin 2) ℂ) (v : planeDiscreteCarrier) :
      a₀ (σ₀ X v) = σ X (a₀ v) :=
    e.map_lie (planeTracelessProjection X) v
  refine ⟨planeOriginalInductionCoefficientEquiv a₀ m, ?_⟩
  intro x t
  have h₀ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ₀ m)
      (σ₀.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) :=
    planeSignedFibre_compactCompatibility ρ₀ σ₀ m
      (planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k))
  have hD : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) :=
    planeSignedFibre_compactCompatibility ρ σ m h
  obtain ⟨Γ₀, h₀c, h₀k, h₀p⟩ :=
    exists_planeOriginalCompactInducedAction
      (planeSignedFibreRepresentation ρ₀ m) σ₀ h₀ x t
  obtain ⟨Γ, hDc, hDk, hDp⟩ :=
    exists_planeOriginalCompactInducedAction
      (planeSignedFibreRepresentation ρ m) σ hD x t
  have hΓ₀ : IsPlaneOriginalNormalizedInducedAction ρ₀ σ₀ m x t Γ₀ :=
    ⟨h₀c, h₀k, h₀p⟩
  have hΓ : IsPlaneOriginalNormalizedInducedAction ρ σ m x t Γ :=
    ⟨hDc, hDk, hDp⟩
  exact ⟨Γ₀, Γ, hΓ₀, hΓ,
    planeOriginalNormalizedInducedAction_natural a₀ σ₀ σ hσ
      m x t Γ₀ Γ hΓ₀ hΓ⟩

end ClassicalFPP.SectionFour.RealPlane
