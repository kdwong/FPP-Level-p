import Mathlib.RingTheory.HopfAlgebra.Convolution
import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes
import ClassicalFPP.SectionFourTrivialPlaneFinePointEquivariance
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule WithConv Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n) (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ p, 0 < d p)
    (he : Function.Injective d) (p : Fin R) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "K₀" => WithConv ((B x) →ₐ[ℂ] ℂ)
local notation "P" => lemma47SplitCompactPointProductEquiv e d hd he
local notation "f" => prescribedPlaneLineFrame e p q
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "OtherFactors" => ((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) ×
  WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)

/-- Insert one point in the original algebraic compact plane. -/
def prescribedPlaneFineSection : O₂ →* K₀ :=
  let insert : O₂ →* Lemma47CompactFactorPoints R j b m :=
    { toFun := fun g ↦ (Pi.mulSingle p g, 1)
      map_one' := Prod.ext (Pi.mulSingle_one p) rfl
      map_mul' := fun g h ↦ by
        apply Prod.ext
        · exact Pi.mulSingle_mul («f» := fun _ : Fin R ↦ O₂) p g h
        · exact (one_mul (1 : OtherFactors)).symm }
  (P).symm.toMonoidHom.comp insert

local notation "planeSection" => prescribedPlaneFineSection e d hd he p

/-- Projection to the original algebraic compact plane. -/
def prescribedPlaneFineProjection : K₀ →* O₂ :=
  let project : Lemma47CompactFactorPoints R j b m →* O₂ :=
    { toFun := fun g ↦ g.1 p
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  project.comp (P).toMonoidHom

local notation "planeProjection" => prescribedPlaneFineProjection e d hd he p
local notation "planeProjectionKernel" => MonoidHom.ker (G := K₀) (M := O₂) planeProjection

theorem prescribedPlaneFineProjection_section (g : O₂) : planeProjection (planeSection g) = g := by
  change (P ((P).symm (Pi.mulSingle p g, 1))).1 p = g
  simp

theorem prescribedPlaneFineSection_comm (g : O₂) (z : planeProjectionKernel) :
    Commute (planeSection g) z.val := by
  apply (P).injective
  rw [map_mul,map_mul]
  change (P ((P).symm (Pi.mulSingle p g, 1))) * P z.val =
    P z.val * (P ((P).symm (Pi.mulSingle p g, 1)))
  rw [(P).apply_symm_apply]
  apply Prod.ext
  · funext i
    change (Pi.mulSingle p g : Fin R → O₂) i * (P z.val).1 i =
      (P z.val).1 i * (Pi.mulSingle p g : Fin R → O₂) i
    by_cases h : i = p
    · subst i
      have hp : (P z.val).1 p = 1 := z.property
      rw [hp, mul_one, one_mul]
    · rw [Pi.mulSingle_eq_of_ne h, one_mul, mul_one]
  · change (1 : OtherFactors) * (P z.val).2 = (P z.val).2 * 1
    exact (Commute.one_left ((P z.val).2)).eq

theorem prescribedPlaneFineSection_diagonal (z : ℂˣ) :
    planeSection (toConv (planeOrthogonalDiagonalPoint z)) =
      toConv (lemma47PlaneDiagonalProbe e d hd he p z) := by
  let u : Lemma47CompactFactorPoints R j b m :=
    (Pi.mulSingle p (toConv (planeOrthogonalDiagonalPoint z)), 1)
  have hp (i : Fin R) :
      (u.1 i).ofConv = planeOrthogonalDiagonalPoint (if i = p then z else 1) := by
    by_cases hi : i = p
    · subst i
      simp [u]
    · simp [u, Pi.mulSingle_eq_of_ne hi, hi, planeOrthogonalDiagonalPoint_one]
  have hr : u.2.2.ofConv = lemma47NativeDiagonalPoint m (fun _ ↦ 1) :=
    (lemma47NativeDiagonalPoint_one (n := m)).symm
  have hs (i : Fin j ⊕ Fin b) : (u.2.1 i).val.val = (1 : ℂ) := rfl
  change (P).symm u = _
  rw [lemma47SplitCompactPointProductEquiv_symm_apply, lemma47PlaneDiagonalProbe, hr]
  simp only [hp, hs]

theorem prescribedPlaneFineSection_factors (g : K₀) :
    ∃ (z : ℂˣ) (s : planeProjectionKernel),
      g = planeSection (toConv (planeOrthogonalDiagonalPoint z)) * s.val ∨
      g = planeSection (toConv (planeOrthogonalDiagonalPoint z)) *
        planeSection (toConv planeOrthogonalReflectionPoint) * s.val := by
  let s : planeProjectionKernel := ⟨(planeSection (planeProjection g))⁻¹ * g, by
    change planeProjection ((planeSection (planeProjection g))⁻¹ * g) = 1
    calc
      _ = (planeProjection (planeSection (planeProjection g)))⁻¹ * planeProjection g :=
        (map_mul planeProjection _ _).trans
          (congrArg (fun z : O₂ ↦ z * planeProjection g)
            (map_inv planeProjection (planeSection (planeProjection g))))
      _ = 1 := by rw [prescribedPlaneFineProjection_section e d hd he p, inv_mul_cancel]⟩
  have h : planeSection (planeProjection g) * s.val = g :=
    mul_inv_cancel_left (planeSection (planeProjection g)) g
  obtain ⟨z,hz | hz⟩ := planeOrthogonalPoint_diagonal_or_reflected (planeProjection g).ofConv
  · have hp : planeProjection g = toConv (planeOrthogonalDiagonalPoint z) :=
      WithConv.ofConv_injective hz
    exact ⟨z, s, .inl (h.symm.trans (congrArg (fun u ↦ planeSection u * s.val) hp))⟩
  · have hp : planeProjection g = toConv (planeOrthogonalDiagonalPoint z) *
        toConv planeOrthogonalReflectionPoint := WithConv.ofConv_injective hz
    refine ⟨z, s, .inr (h.symm.trans ?_)⟩
    rw [hp, map_mul]

end ClassicalFPP.SectionFour
