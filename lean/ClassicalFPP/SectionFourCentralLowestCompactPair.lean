import AlgebraicFPP.Symplectic.IntermediateLie
import ClassicalFPP.CompactLeviRationalGKModule
import ClassicalFPP.SectionFourCentralLowestCommonTangent
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourCentralOrdinaryCommonSubspaces
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise

/-! The compact Levi tangent pair restricted to the full common compact
stabilizer, with the prescribed central Cartan lift. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)
local notation "hK" => compactCoordinateAlgebraicPointsSeparate n
local notation "hB" => compactLeviComplexAlgebraicPointsSeparate n (signedContent μ)
local notation "Q" => (R).compactLeviTangentPair hK hB
local notation "q" => centralOriginalCommonLeviComplexRestriction s hs μ
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The actual compact Levi tangent algebra under the entire common
compact stabilizer, including disconnected components. -/
def centralOriginalLowestCompactPair :
    GKCoordinates T ((R).compactLeviTangent hK) :=
  coordinateRestrictedPair (Q) (q)

def centralOriginalLowestCompactRestriction :
    GKCoordinates.CompactRestriction (Q)
      (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform) :=
  coordinatePairRestriction (Q) (q)

/-- The common Cartan acts on the selected lowest compact Levi type
through the original compact Levi tangent algebra. -/
def centralOriginalLowestCompactLie :
    (G).cartan →ₗ⁅ℂ⁆ (R).compactLeviTangent hK :=
  (Q).inclusion.comp
    (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform)

theorem centralOriginalLowestCompactLie_inclusion :
    (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform).comp
      (C).inclusion =
        (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).inclusion := by
  apply LieHom.ext
  intro D
  change (Q).inclusion
      (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform
        ((C).inclusion D)) =
    (Q).inclusion (coordinateTangentMap (q) D)
  rw [centralOriginalLowestCartanTangent_common_inclusion]

/-- The selected compact Cartan lift has precisely the compact average
as its image in the ambient symplectic Lie algebra. -/
theorem centralOriginalLowestCompactLie_ambient (H : (G).cartan) :
    (P).k.incl (((R).compactLeviTangent hK).incl
      (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform H)) =
        (centralOriginalCompactAverageCartanLinear
          s hs hpos μ hμ hlen hform H).val := by
  have h₁ := DFunLike.congr_fun ((R).compactLeviTangentPair_inclusion hK hB)
    (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H)
  have h₂ := DFunLike.congr_fun ((R).compactLieAtLeviGroup_inclusion hK)
    (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H)
  have h₃ := centralOriginalLowestCartanTangent_inclusion
    s hs hpos μ hμ hlen hform H
  change (P).k.incl (((R).compactLeviTangent hK).incl
      ((Q).inclusion (centralOriginalLowestCartanTangent
        s hs hpos μ hμ hlen hform H))) = _
  calc
    _ = (P).k.incl (((R).compactLieAtLeviGroup hK).inclusion
        (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H)) :=
          congrArg (P).k.incl h₁
    _ = (R).ambientPair.inclusion
        (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) := h₂
    _ = _ := by
      change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
        (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) = _
      simpa [centralOriginalCompactAverageCartanLinear_apply] using h₃

/-- The ambient inclusion of the compact Levi tangent pair is rational
for the full common compact group. -/
theorem centralOriginalLowestCompactPair_ambient_adjoint :
    let j : (R).compactLeviTangent hK →ₗ[ℂ] g :=
      (P).k.incl.toLinearMap.comp
        ((R).compactLeviTangent hK).incl.toLinearMap
    (j.rTensor T).comp
        (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).adjoint.coact =
      (centralOriginalCommonAmbientPair s hs μ).adjoint.coact.comp j := by
  let j₁ := ((R).compactLeviTangent hK).incl.toLinearMap
  let j₂ := (P).k.incl.toLinearMap
  let j := j₂.comp j₁
  letI := (Q).adjoint
  letI := (R).ambientPair.adjoint
  have h₁ := (R).compactLeviTangentPair_adjoint hK hB
  have h₂ := (R).compactLieAtLeviGroup_adjoint hK
  have hBco : (j.rTensor B).comp (Q).adjoint.coact =
      (R).ambientPair.adjoint.coact.comp j := by
    change ((j₂.comp j₁).rTensor B).comp (Q).adjoint.coact =
      (R).ambientPair.adjoint.coact.comp (j₂.comp j₁)
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, h₁,
      ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]
  let F : Hom ℂ B ((R).compactLeviTangent hK) g := ⟨j, hBco⟩
  letI : TauCeti.Comodule ℂ T ((R).compactLeviTangent hK) :=
    corestrictRationalComodule (q).toCoalgHom (Q).adjoint
  letI : TauCeti.Comodule ℂ T g :=
    corestrictRationalComodule (q).toCoalgHom (R).ambientPair.adjoint
  have h := (corestrictHom (q).toCoalgHom F).map_coact
  change (j.rTensor T).comp
      (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).adjoint.coact =
    (corestrictRationalComodule (q).toCoalgHom (R).ambientPair.adjoint).coact.comp j at h
  have hc : corestrictRationalComodule (q).toCoalgHom (R).ambientPair.adjoint =
      (centralOriginalCommonAmbientPair s hs μ).adjoint :=
    centralOriginalCommonAdjoint_eq_corestrict_contentLevi s hs μ
  exact h.trans (congrArg
    (fun d : TauCeti.Comodule ℂ T g ↦ d.coact.comp j) hc)

/-- The full common compact stabilizer fixes the selected compact
Cartan lift, including on disconnected components. -/
theorem centralOriginalLowestCompactLie_adjoint :
    ((centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform).toLinearMap.rTensor T).comp
      (C).adjoint.coact =
    (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).adjoint.coact.comp
      (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform).toLinearMap := by
  let j : (R).compactLeviTangent hK →ₗ[ℂ] g :=
    (P).k.incl.toLinearMap.comp ((R).compactLeviTangent hK).incl.toLinearMap
  have hj : Function.Injective j := fun _ _ h ↦
    Subtype.val_injective (Subtype.val_injective h)
  have ht : Function.Injective (j.rTensor T) :=
    Module.Flat.rTensor_preserves_injective_linearMap j hj
  apply LinearMap.ext
  intro H
  apply ht
  have hco := LinearMap.congr_fun
    (centralOriginalLowestCompactPair_ambient_adjoint
      s hs hpos μ hμ hlen hform) (centralOriginalLowestCompactLie
        s hs hpos μ hμ hlen hform H)
  have hfix := centralOriginalCommonAdjoint_fixes_cartan
    s hs μ hlen hform
    (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform H)
  have hmap := centralOriginalLowestCompactLie_ambient
    s hs hpos μ hμ hlen hform H
  change (j.rTensor T)
      ((centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform).toLinearMap.rTensor T
        ((C).adjoint.coact H)) =
    (j.rTensor T)
      ((centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).adjoint.coact
        (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform H))
  rw [centralOriginalCommonCartanPair_adjoint_trivial
    s hs μ hlen hform H]
  calc
    _ = j (centralOriginalLowestCompactLie
        s hs hpos μ hμ hlen hform H) ⊗ₜ[ℂ] (1 : T) := by
          simp only [LinearMap.rTensor_tmul]
          rfl
    _ = (centralOriginalCommonAmbientPair s hs μ).adjoint.coact
        (j (centralOriginalLowestCompactLie
          s hs hpos μ hμ hlen hform H)) := by
            rw [show j (centralOriginalLowestCompactLie
              s hs hpos μ hμ hlen hform H) =
                (centralOriginalCompactAverageCartanLinear
                  s hs hpos μ hμ hlen hform H).val from hmap]
            exact hfix.symm
    _ = _ := hco.symm

/-- The common compact action on the Levi tangent algebra is the
restriction of the ambient adjoint action along its actual inclusion. -/
instance (priority := 100) centralLowestCompactPresentation :
    (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).Presentation := by
  let j₀ := (P).k.incl.comp ((R).compactLeviTangent hK).incl
  have hj : j₀.comp (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform).inclusion =
      (centralOriginalCommonAmbientPair s hs μ).inclusion := by
    rw [← centralOriginalLowestCompactLie_inclusion s hs hpos μ hμ hlen hform]
    have hc : j₀.comp (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform) =
        centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform := by
      apply LieHom.ext
      intro H
      exact centralOriginalLowestCompactLie_ambient s hs hpos μ hμ hlen hform H
    exact (congrArg (fun f : (G).cartan →ₗ⁅ℂ⁆ g ↦ f.comp (C).inclusion) hc).trans
      (centralOriginalCompactAverageLie_inclusion s hs hpos μ hμ hlen hform)
  exact (centralCommonCartanPresentation s hs μ hlen hform).intermediateLie
    (centralCommonAmbientPresentation s hs μ)
    (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform)
    (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform)
    (centralOriginalLowestCompactLie_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalLowestCompactLie_adjoint s hs hpos μ hμ hlen hform)
    j₀ (fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h)) hj
    (centralOriginalLowestCompactPair_ambient_adjoint s hs hpos μ hμ hlen hform)

/-- The same selected lowest compact Levi type, restricted as a rational
representation of the full common compact stabilizer. -/
def centralOriginalLowestTypeRestricted
    (τ : LeviCompactType B) :
    Representations (centralOriginalLowestCompactPair s hs hpos μ hμ hlen hform) :=
  Representations.restrictCompact
    (centralOriginalLowestCompactRestriction s hs hpos μ hμ hlen hform)
    ((R).compactLeviRationalModule hK hB
      (originalCompactLeviAmbient_inclusion_injective n (signedContent μ))
      τ.action)

end ClassicalFPP.SectionFour
