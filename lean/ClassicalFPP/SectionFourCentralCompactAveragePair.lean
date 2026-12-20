import ClassicalFPP.SectionFourCentralCompactAverageLie
import ClassicalFPP.SectionFourCentralOrdinaryCartanPairCompatibility
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise
import ClassicalFPP.ParabolicInflation

/-! Compatibility of the compact Cartan projection with the actual full compact pair. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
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
local notation "B" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Every tangent vector of the full common compact stabilizer is fixed
by the original Cartan involution, as an element of the common Cartan. -/
theorem centralOriginalCommonCartan_inclusion_theta_fixed
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (G).thetaCartan ((C).inclusion D) = (C).inclusion D := by
  let P₀ := originalSymplecticCartanPair n
  have hi := DFunLike.congr_fun
    (centralOriginalCommonCartanPair_original_inclusion s hs μ hlen hform) D
  have hk : (((C).inclusion D : (G).cartan) : g) ∈ P₀.k := by
    change (((centralCommonCartan s hs).incl.comp (C).inclusion) D) ∈ P₀.k
    rw [hi]
    have hr : P₀.inclusion
        (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D) ∈
        P₀.inclusion.range := ⟨_, rfl⟩
    rw [P₀.range_eq_fixed] at hr
    exact hr
  have hθ := (cartan_compact_iff_theta_fixed P₀ _).mp hk
  apply Subtype.ext
  calc
    ((G).thetaCartan ((C).inclusion D) : g) =
        complexificationLieEquiv P₀.theta (((C).inclusion D : (G).cartan) : g) :=
      (G).theta_include ((C).inclusion D)
    _ = (((C).inclusion D : (G).cartan) : g) := hθ

/-- The compact-average Lie map agrees with the actual compact tangent
inclusion, including all finite components of the underlying group. -/
theorem centralOriginalCompactAverageLie_inclusion :
    (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform).comp (C).inclusion =
      (P).inclusion := by
  apply LieHom.ext
  intro D
  have hθ := centralOriginalCommonCartan_inclusion_theta_fixed
    s hs hpos μ hμ hlen hform D
  have hi := DFunLike.congr_fun
    (centralOriginalCommonCartanPair_inclusion s hs μ hlen hform) D
  change centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform
    ((C).inclusion D) = (P).inclusion D
  have ha := centralOriginalCompactAverageLie_apply
    s hs hpos μ hμ hlen hform ((C).inclusion D)
  have hθval := congrArg (fun H : (G).cartan => (H : g)) hθ
  have hhalf : (1 / 2 : ℂ) •
      ((((C).inclusion D : (G).cartan) : g) + (((C).inclusion D : (G).cartan) : g)) =
      (((C).inclusion D : (G).cartan) : g) := by
    rw [← two_smul ℂ, smul_smul]
    norm_num
  calc
    centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform ((C).inclusion D) =
        (1 / 2 : ℂ) •
          (((C).inclusion D : (G).cartan) : g) +
            (1 / 2 : ℂ) • ((G).thetaCartan ((C).inclusion D)).val := by
      rw [ha, smul_add]
    _ = (1 / 2 : ℂ) •
        ((((C).inclusion D : (G).cartan) : g) +
          (((C).inclusion D : (G).cartan) : g)) := by
      rw [← smul_add, hθval]
    _ = (((C).inclusion D : (G).cartan) : g) := hhalf
    _ = (P).inclusion D := hi

/-- The compact-average Lie map intertwines the actual rational adjoint
coactions of the full common compact group. -/
theorem centralOriginalCompactAverageLie_coaction :
    ((centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform).toLinearMap.rTensor B).comp
        (C).adjoint.coact =
      (P).adjoint.coact.comp
        (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform).toLinearMap := by
  apply LinearMap.ext
  intro H
  have hc := centralOriginalCommonCartanPair_adjoint_trivial s hs μ hlen hform H
  have hp := centralOriginalCommonAdjoint_fixes_cartan s hs μ hlen hform
    (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform H)
  change ((centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform).toLinearMap.rTensor B)
      ((C).adjoint.coact H) =
    (P).adjoint.coact (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform H)
  rw [hc]
  change (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform H) ⊗ₜ[ℂ]
      (1 : B) = _
  change (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform H).val ⊗ₜ[ℂ]
      (1 : B) = _
  exact hp.symm

end ClassicalFPP.SectionFour
