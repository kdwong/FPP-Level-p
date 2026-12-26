import ClassicalFPP.ConjugateExteriorNaturality
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.PairHermitianDual

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.LieCochain

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (γ : PairConjugation P)
  (hinc : H.incl.comp Q.inclusion = P.inclusion) (hQ : Function.Surjective Q.inclusion)

include hinc hQ in
/-- The full differentiated compact subalgebra is stable under the real conjugation. -/
theorem fullSubpair_conjugation_mem (x : g) (hx : x ∈ H) : γ.lie x ∈ H := by
  obtain ⟨D, hD⟩ := hQ ⟨x, hx⟩
  have hi (E : AlgebraicGroupLieAlgebra ℂ B) : (Q.inclusion E : g) = P.inclusion E :=
    DFunLike.congr_fun hinc E
  have hx' : x = P.inclusion D := (congrArg Subtype.val hD).symm.trans (hi D)
  rw [hx', γ.inclusion, ← hi]
  exact (Q.inclusion (γ.coordinate.tangent D)).property

local notation "W" => g ⧸ H.toSubmodule
local notation "q" => H.toSubmodule.mkQ

/-- Real conjugation on the relative quotient, obtained from the full compact subpair. -/
def relativeQuotientConjugation : (W) ≃ₛₗ[starRingEnd ℂ] (W) := by
  let f := H.toSubmodule.mapQ H.toSubmodule γ.lie.toLinearMap
    (fun x hx ↦ fullSubpair_conjugation_mem H P Q γ hinc hQ x hx)
  have hf : Function.Involutive f := by
    intro w
    obtain ⟨x, rfl⟩ := H.toSubmodule.mkQ_surjective w
    change q (γ.lie (γ.lie x)) = q x
    rw [γ.involutive x]
  exact
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_add' := f.map_add
      map_smul' := f.map_smulₛₗ }

theorem relativeQuotientConjugation_mkQ (x : g) :
    relativeQuotientConjugation H P Q γ hinc hQ (q x) = q (γ.lie x) := rfl

theorem relativeQuotientConjugation_involutive :
    Function.Involutive (relativeQuotientConjugation H P Q γ hinc hQ) :=
  (relativeQuotientConjugation H P Q γ hinc hQ).left_inv

variable (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap) (hB : AlgebraicPointsSeparate B)

local notation "Cq" => quotientAdjointComodule H P Q hi hB
local notation "c" => relativeQuotientConjugation H P Q γ hinc hQ

/-- The quotient conjugation intertwines algebraic points with their conjugates. -/
theorem relativeQuotientConjugation_atPoint (p : WithConv (B →ₐ[ℂ] ℂ)) (w : W) :
    (c) (atPoint p.ofConv (Cq) w) =
      atPoint (γ.coordinate.point p).ofConv (Cq) ((c) w) := by
  obtain ⟨x, rfl⟩ := H.toSubmodule.mkQ_surjective w
  rw [atPoint_quotientAdjoint, relativeQuotientConjugation_mkQ,
    relativeQuotientConjugation_mkQ, atPoint_quotientAdjoint, γ.adjoint]

/-- The actual conjugation on every relative exterior factor. -/
def relativeExteriorConjugation (n : ℕ) :
    (⋀[ℂ]^n (W)) ≃ₛₗ[starRingEnd ℂ] (⋀[ℂ]^n (W)) :=
  conjugateExteriorEquiv (c) n

theorem relativeExteriorConjugation_ιMulti (n : ℕ) (v : Fin n → g) :
    relativeExteriorConjugation H P Q γ hinc hQ n
        (exteriorPower.ιMulti ℂ n (fun i ↦ q (v i))) =
      exteriorPower.ιMulti ℂ n (fun i ↦ q (γ.lie (v i))) := by
  rw [relativeExteriorConjugation, conjugateExteriorEquiv_ιMulti]
  rfl

theorem relativeExteriorConjugation_involutive (n : ℕ) :
    Function.Involutive (relativeExteriorConjugation H P Q γ hinc hQ n) :=
  conjugateExteriorMap_involutive (c).toLinearMap
    (relativeQuotientConjugation_involutive H P Q γ hinc hQ) n

/-- Exterior conjugation intertwines the rational compact action in every degree. -/
theorem relativeExteriorConjugation_atPoint (n : ℕ)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (w : ⋀[ℂ]^n (W)) :
    relativeExteriorConjugation H P Q γ hinc hQ n
        (atPoint p.ofConv (exteriorPowerComodule (Cq) n) w) =
      atPoint (γ.coordinate.point p).ofConv (exteriorPowerComodule (Cq) n)
        (relativeExteriorConjugation H P Q γ hinc hQ n w) := by
  rw [exteriorPower_atPoint, exteriorPower_atPoint]
  exact conjugateExteriorMap_natural (c).toLinearMap _ _
    (relativeQuotientConjugation_atPoint H P Q γ hinc hQ hi hB p) n w

end ClassicalFPP.LieCochain
