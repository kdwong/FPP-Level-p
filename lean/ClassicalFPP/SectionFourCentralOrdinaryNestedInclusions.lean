import ClassicalFPP.SectionFourCentralOrdinaryIntersectionPairs
import ClassicalFPP.SectionFourCentralOrdinaryProjectionRational
import ClassicalFPP.ParabolicDeterminantTwist

/-! Comparison of the nested rational actions with their original
parabolic actions after restriction to the full common compact group. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "I" => centralOriginalInnerParabolic s hs hpos μ hμ hlen hform
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "J" => centralOriginalCartanParabolic s hs hpos μ hμ hlen hform
local notation "C" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)

/-- The ordinary parabolic inclusion remains rational after restricting
its full compact action to the common compact stabilizer. -/
theorem centralOriginalCommonOrdinaryParabolicInclusion_adjoint :
    ((S).incl.toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
        (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact =
      (P).adjoint.coact.comp (S).incl.toLinearMap := by
  let i := (S).incl.toLinearMap
  let d := (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint
  let c := (centralOriginalOrdinaryAmbientPair s hs).adjoint
  letI := d
  letI := c
  let F : Hom ℂ B S g := ⟨i,
    centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform⟩
  let φ := (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom
    (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom F).map_coact
  change (i.rTensor A).comp (corestrictRationalComodule φ d).coact =
    (corestrictRationalComodule φ c).coact.comp i at h
  rw [centralOriginalCommonAdjoint_eq_corestrict_ordinary s hs μ] at h
  exact h

/-- The inclusion of the actual inner parabolic into the ordinary
parabolic intertwines their rational actions under the full common
compact stabilizer. -/
theorem centralOriginalCommonInnerToOuter_adjoint :
    ((centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap.rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact.comp
        (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap := by
  let f := (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap
  let i := (S).incl.toLinearMap
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
        (P).adjoint.coact.comp (i.comp f) := by
    exact centralOriginalCommonInnerParabolicPair_adjoint s hs hpos μ hμ hlen hform
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact
    (P).adjoint.coact f i Subtype.val_injective hV
    (centralOriginalCommonOrdinaryParabolicInclusion_adjoint
      s hs hpos μ hμ hlen hform)

/-- The original theta-stable parabolic inclusion remains rational
after restriction to the common compact stabilizer. -/
theorem centralOriginalCommonContentParabolicInclusion_adjoint :
    let Q := originalContentParabolic n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
    (Q.q.incl.toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
        Q.parabolicPair.adjoint).coact =
      (P).adjoint.coact.comp Q.q.incl.toLinearMap := by
  let Q := originalContentParabolic n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
  let i := Q.q.incl.toLinearMap
  let d := Q.parabolicPair.adjoint
  let c := Q.ambientPair.adjoint
  letI := d
  letI := c
  let F : Hom ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)) Q.q g :=
    ⟨i, Q.parabolic_adjoint⟩
  let φ := (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom φ F).map_coact
  change (i.rTensor A).comp (corestrictRationalComodule φ d).coact =
    (corestrictRationalComodule φ
      (originalCompactLeviAmbientPair n (signedContent μ)).adjoint).coact.comp i at h
  rw [centralOriginalCommonAdjoint_eq_corestrict_contentLevi s hs μ] at h
  exact h

/-- The inclusion of the actual compact-Cartan parabolic into the
original theta-stable parabolic intertwines their rational actions. -/
theorem centralOriginalCommonCartanToOriginal_adjoint :
    let Q := originalContentParabolic n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
    ((centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform).toLinearMap.rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      Q.parabolicPair.adjoint).coact.comp
        (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform).toLinearMap := by
  let Q := originalContentParabolic n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
  let f := (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform).toLinearMap
  let i := Q.q.incl.toLinearMap
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
        (P).adjoint.coact.comp (i.comp f) := by
    exact centralOriginalCommonCartanParabolicPair_adjoint s hs hpos μ hμ hlen hform
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      Q.parabolicPair.adjoint).coact
    (P).adjoint.coact f i Subtype.val_injective hV
    (centralOriginalCommonContentParabolicInclusion_adjoint
      s hs hpos μ hμ hlen hform)

/-- The ordinary Levi inclusion remains rational after restriction
from the ordinary compact stabilizer to the full common stabilizer. -/
theorem centralOriginalCommonOrdinaryLeviInclusion_adjoint :
    ((G).levi.incl.toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
        (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact =
      (P).adjoint.coact.comp (G).levi.incl.toLinearMap := by
  let i := (G).levi.incl.toLinearMap
  let d := (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint
  let c := (centralOriginalOrdinaryAmbientPair s hs).adjoint
  letI := d
  letI := c
  let F : Hom ℂ B (G).levi g := ⟨i,
    centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform⟩
  let φ := (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom φ F).map_coact
  change (i.rTensor A).comp (corestrictRationalComodule φ d).coact =
    (corestrictRationalComodule φ c).coact.comp i at h
  rw [centralOriginalCommonAdjoint_eq_corestrict_ordinary s hs μ] at h
  exact h

/-- Inclusion of the common Cartan into the ordinary Levi intertwines
the full common compact rational actions. -/
theorem centralOriginalCommonCartanToOrdinaryLevi_adjoint :
    ((LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi).toLinearMap.rTensor A).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact.comp
        (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi).toLinearMap := by
  let f := (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi).toLinearMap
  let i := (G).levi.incl.toLinearMap
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact =
        (P).adjoint.coact.comp (i.comp f) := by
    exact centralOriginalCommonCartanPair_adjoint s hs μ hlen hform
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact
    (P).adjoint.coact f i Subtype.val_injective hV
    (centralOriginalCommonOrdinaryLeviInclusion_adjoint
      s hs hpos μ hμ hlen hform)

/-- The ordinary Levi retraction remains rational after restricting
the full ordinary compact action to the full common compact group. -/
theorem centralOriginalCommonOrdinaryLeviProjection_adjoint :
    ((centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
        (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact =
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact.comp
        (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap := by
  let p := (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap
  let d := (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint
  let c := (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint
  letI := d
  letI := c
  let F : Hom ℂ B S (G).levi := ⟨p,
    centralOriginalOrdinaryLeviProjection_adjoint s hs hpos μ hμ hlen hform⟩
  let φ := (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom φ F).map_coact
  exact h

/-- The Levi retraction of the actual inner parabolic intertwines its
rational common compact action with the action on the common Cartan. -/
theorem centralOriginalCommonInnerLeviProjection_adjoint :
    ((centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform).toLinearMap.rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact.comp
      (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform).toLinearMap := by
  let f := (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform).toLinearMap
  let i := (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi).toLinearMap
  let k := (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform).toLinearMap
  let p := (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap
  have hcomp : i.comp f = p.comp k := rfl
  have hk := centralOriginalCommonInnerToOuter_adjoint s hs hpos μ hμ hlen hform
  have hp := centralOriginalCommonOrdinaryLeviProjection_adjoint
    s hs hpos μ hμ hlen hform
  change (p.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
        (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact =
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact.comp p at hp
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact.comp
        (i.comp f) := by
    rw [hcomp]
    calc
      ((p.comp k).rTensor A).comp
          (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
          (p.rTensor A).comp ((k.rTensor A).comp
            (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact) := by
        rw [LinearMap.rTensor_comp]
        rfl
      _ = (p.rTensor A).comp
          ((corestrictRationalComodule
            (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
            (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint).coact.comp k) := by
        rw [hk]
      _ = ((corestrictRationalComodule
          (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
          (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact.comp p).comp k := by
        exact congrArg (fun t => t.comp k) hp
      _ = _ := rfl
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonOrdinaryComplexRestriction s hs μ).toCoalgHom
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint).coact
    f i (by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : (G).levi => (z : g)) h) hV
    (centralOriginalCommonCartanToOrdinaryLevi_adjoint
      s hs hpos μ hμ hlen hform)

/-- The original theta-stable Levi inclusion remains rational after
restriction to the full common compact stabilizer. -/
theorem centralOriginalCommonContentLeviInclusion_adjoint :
    ((R).l.incl.toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
        (R).leviPair.adjoint).coact =
      (P).adjoint.coact.comp (R).l.incl.toLinearMap := by
  let i := (R).l.incl.toLinearMap
  let d := (R).leviPair.adjoint
  let c := (R).ambientPair.adjoint
  letI := d
  letI := c
  let F : Hom ℂ C (R).l g := ⟨i, (R).levi_adjoint⟩
  let φ := (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom φ F).map_coact
  change (i.rTensor A).comp (corestrictRationalComodule φ d).coact =
    (corestrictRationalComodule φ
      (originalCompactLeviAmbientPair n (signedContent μ)).adjoint).coact.comp i at h
  rw [centralOriginalCommonAdjoint_eq_corestrict_contentLevi s hs μ] at h
  exact h

/-- Inclusion of the common Cartan into the original theta-stable
Levi intertwines the full common compact rational actions. -/
theorem centralOriginalCommonCartanToContentLevi_adjoint :
    ((LieSubalgebra.inclusion (G).cartan_le_levi).toLinearMap.rTensor A).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact.comp
        (LieSubalgebra.inclusion (G).cartan_le_levi).toLinearMap := by
  let f := (LieSubalgebra.inclusion (G).cartan_le_levi).toLinearMap
  let i := (R).l.incl.toLinearMap
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact =
        (P).adjoint.coact.comp (i.comp f) := by
    exact centralOriginalCommonCartanPair_adjoint s hs μ hlen hform
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact
    (P).adjoint.coact f i Subtype.val_injective hV
    (centralOriginalCommonContentLeviInclusion_adjoint
      s hs hpos μ hμ hlen hform)

/-- The original theta-stable Levi retraction remains rational under
the full common compact subgroup. -/
theorem centralOriginalCommonContentLeviProjection_adjoint :
    ((R).projection.toLinearMap.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
        (R).parabolicPair.adjoint).coact =
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact.comp (R).projection.toLinearMap := by
  let p := (R).projection.toLinearMap
  let d := (R).parabolicPair.adjoint
  let c := (R).leviPair.adjoint
  letI := d
  letI := c
  let F : Hom ℂ C (R).q (R).l := ⟨p, (R).projection_rational⟩
  let φ := (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
  letI := corestrictRationalComodule φ d
  letI := corestrictRationalComodule φ c
  have h := (corestrictHom φ F).map_coact
  exact h

/-- The Levi retraction of the actual compact-Cartan parabolic is
rational for the full common compact action. -/
theorem centralOriginalCommonCartanLeviProjection_adjoint :
    ((centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform).toLinearMap.rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact.comp
      (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform).toLinearMap := by
  let f := (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform).toLinearMap
  let i := (LieSubalgebra.inclusion (G).cartan_le_levi).toLinearMap
  let k := (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform).toLinearMap
  let p := (R).projection.toLinearMap
  have hcomp : i.comp f = p.comp k := rfl
  have hk := centralOriginalCommonCartanToOriginal_adjoint s hs hpos μ hμ hlen hform
  have hp := centralOriginalCommonContentLeviProjection_adjoint
    s hs hpos μ hμ hlen hform
  change (p.rTensor A).comp
      (corestrictRationalComodule
        (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
        (R).parabolicPair.adjoint).coact =
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact.comp p at hp
  have hV : ((i.comp f).rTensor A).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact.comp (i.comp f) := by
    rw [hcomp]
    calc
      ((p.comp k).rTensor A).comp
          (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
          (p.rTensor A).comp ((k.rTensor A).comp
            (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact) := by
        rw [LinearMap.rTensor_comp]
        rfl
      _ = (p.rTensor A).comp
          ((corestrictRationalComodule
            (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
            (R).parabolicPair.adjoint).coact.comp k) := by
        rw [hk]
      _ = ((corestrictRationalComodule
          (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
          (R).leviPair.adjoint).coact.comp p).comp k := by
        exact congrArg (fun t => t.comp k) hp
      _ = _ := rfl
  exact ProperThetaStableParabolic.coact_inclusion
    (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact
    (corestrictRationalComodule
      (centralOriginalCommonLeviComplexRestriction s hs μ).toCoalgHom
      (R).leviPair.adjoint).coact
    f i (by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : (R).l => (z : g)) h) hV
    (centralOriginalCommonCartanToContentLevi_adjoint
      s hs hpos μ hμ hlen hform)

/-- On the tangent Lie algebra of the full common compact group, the
inner Levi retraction agrees with its common Cartan inclusion. -/
theorem centralOriginalCommonInnerLeviProjection_inclusion :
    (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform).comp
      (centralOriginalCommonInnerParabolicPair s hs hpos μ hμ hlen hform).inclusion =
    (centralOriginalCommonCartanPair s hs μ hlen hform).inclusion := by
  apply LieHom.ext
  intro D
  exact centralOriginalInnerLeviProjection_retraction s hs hpos μ hμ hlen hform _

/-- On the same tangent Lie algebra, the compact-Cartan Levi
retraction agrees with its common Cartan inclusion. -/
theorem centralOriginalCommonCartanLeviProjection_inclusion :
    (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform).comp
      (centralOriginalCommonCartanParabolicPair s hs hpos μ hμ hlen hform).inclusion =
    (centralOriginalCommonCartanPair s hs μ hlen hform).inclusion := by
  apply LieHom.ext
  intro D
  exact centralOriginalCartanLeviProjection_retraction s hs hpos μ hμ hlen hform _

end ClassicalFPP.SectionFour


