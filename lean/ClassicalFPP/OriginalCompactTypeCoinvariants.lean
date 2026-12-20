import ClassicalFPP.CompactTypeGradingSimplicity
import ClassicalFPP.OriginalCompactHighestGrading

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

/-- Simplicity for an original compact type and any actual parabolic whose
grading is the prescribed dominant original compact diagonal. -/
theorem originalCompactType_nilradical_simple_of_parameter
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (originalSymplecticCartanPair (n + 1)) B)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)))
    (hB : AlgebraicPointsSeparate B)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hconn : ∀ e : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1),
      e * e = e → e = 0 ∨ e = 1)
    (c : Fin (n + 1) → ℝ) (hc : Antitone c)
    (hG : (Q.grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) =
      originalNativeParameterElement (n + 1) c)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    let T := (originalSymplecticCartanPair (n + 1)).compactTypePairModule hA δ
    let OT := Q.compactOppositeTypeCoefficient hA hB T
    let W := Q.CompactOppositeNilradicalCoinvariants hA hB OT
    letI := Q.compactOppositeNilradicalCoinvariantCoaction hA hB OT
    Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤ := by
  let P := originalSymplecticCartanPair (n + 1)
  let T := P.compactTypePairModule hA δ
  letI : FiniteDimensional ℂ T.V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  let G : P.k := ⟨originalNativeParameterElement (n + 1) c,
    originalNativeParameterElement_compact (n + 1) c⟩
  let z : ℂ := ∑ i, (ν i : ℂ) * (c i : ℂ)
  let assertion (U : Module.End ℂ (Fin δ.dim → ℂ)) : Prop :=
    (⨆ t : ℂ, U.eigenspace t) = ⊤ ∧ U.eigenspace z ≠ ⊥ ∧
      ∀ t : ℂ, z.re < t.re → U.eigenspace t = ⊥
  have hs : assertion (P.compactRationalAction δ.action G) :=
    originalCompactType_diagonalGrading n hA δ hconn ν hδ c hc
  have hGk : Q.compactGradingElement = G := Subtype.ext hG
  have he : T.action Q.compactGradingElement = P.compactRationalAction δ.action G :=
    (congrArg (fun Y ↦ T.action Y) hGk).trans rfl
  have hgrading : assertion (T.action Q.compactGradingElement) :=
    (congrArg assertion he).mpr hs
  exact Q.compactType_nilradicalCoinvariants_simple_of_grading hA hB T hconn
    (P.compactTypePairModule_irreducible hA δ) z hgrading.1 hgrading.2.2 hgrading.2.1

/-- The actual compact nilradical quotient for the original signed-content
parabolic is nonzero and simple. All grading assertions are proved from
the prescribed original highest weight; no Hermitian form is assumed. -/
theorem originalContentCompactType_nilradical_simple
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)))
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hconn : ∀ e : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1),
      e * e = e → e = 0 ∨ e = 1)
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (hB : AlgebraicPointsSeparate
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)))
    (ν : Fin (n + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    let Q := originalContentParabolic (n + 1) μ hμ hc
    let T := (originalSymplecticCartanPair (n + 1)).compactTypePairModule hA δ
    let OT := Q.compactOppositeTypeCoefficient hA hB T
    let W := Q.CompactOppositeNilradicalCoinvariants hA hB OT
    letI := Q.compactOppositeNilradicalCoinvariantCoaction hA hB OT
    Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)) W,
      S = ⊥ ∨ S = ⊤ := by
  exact originalCompactType_nilradical_simple_of_parameter n
    (originalContentParabolic (n + 1) μ hμ hc) hA hB δ hconn
    (signedContent μ) (signedContent_antitone μ hμ) rfl ν hδ

end ClassicalFPP.SectionFour
