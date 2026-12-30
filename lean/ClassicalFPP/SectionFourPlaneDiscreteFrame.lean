import ClassicalFPP.SectionFourProposition45QuotientTransport
import ClassicalFPP.SectionFourProposition45Auxiliary
import ClassicalFPP.SectionFourProposition45PlaneMap
import ClassicalFPP.SectionFourProposition45PlaneHaar
import ClassicalFPP.SectionFourProposition45WallDegree
import ClassicalFPP.SectionFourProposition45OppositeRay
import ClassicalFPP.SectionFourOrdinaryHaarPairing
import ClassicalFPP.SectionFourZeroSignFlagStages
import ClassicalFPP.SectionFourCentralDualSplitFlag

import ClassicalFPP.SectionFourCentralLinearLeviTransport
import ClassicalFPP.SectionFourOrdinaryFlagLeviProjection
import ClassicalFPP.SplitLinearTemperedInduction

/-! The discrete tensor in the ordinary frame of the mixed split flag. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

section Planes

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hp : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform

/-- Conjugation by the compact frame identifies the two Levi Lie
algebras. Surjectivity follows from the block formula for the
projection of an element already in the Levi. -/
theorem centralOrdinaryFrameLie_bijective
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (jₓ : lemma47OriginalSplitLeviLie r x.val →ₗ⁅ℂ⁆ (G).levi)
    (hjₓ : ∀ X, (jₓ X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val) :
    Function.Bijective jₓ := by
  let E := symplecticComplexification (I := Fin r)
  let Φ := centralRealSplitCoordinates s hs
  have hj (X : lemma47OriginalSplitLeviLie r x.val) :
      Φ (jₓ X).val = E X.val := by
    rw [hjₓ]
    exact centralOrdinaryFramePoint_adjoint hs X.val
  constructor
  · intro X Y h
    apply Subtype.ext
    apply E.injective
    change E X.val = E Y.val
    rw [← hj, ← hj, h]
  · intro Y
    let v := E.symm (Φ Y.val)
    have hv : v ∈ lemma47OriginalSplitLeviLie r x.val := by
      apply (mem_lemma47SplitLeviMatrixLie x.val (E v)).mpr
      intro i k hik
      have eq := centralOrdinaryLeviProjection_matrix hs hp η hη hlen hform J x hx
        (LieSubalgebra.inclusion J.levi_le_outer Y) i k
      rw [J.outer_retraction, if_neg hik] at eq
      rw [show E v = Φ Y.val from E.apply_symm_apply _]
      exact eq
    refine ⟨⟨v, hv⟩, Subtype.ext (Φ.injective ?_)⟩
    exact (hj ⟨v, hv⟩).trans (E.apply_symm_apply _)

/-- The differential of the real compact frame restricts on every
linear plane to a traceless projection of a real matrix. -/
theorem centralOrdinaryFrame_realPlane
    (x : centralSplitFunctions s hs)
    (jₓ : lemma47OriginalSplitLeviLie r x.val →ₗ⁅ℂ⁆ (G).levi)
    (hjₓ : ∀ X, (jₓ X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val)
    (X : lemma47OriginalSplitLeviLie r x.val)
    (Y : LieAlgebra.Symplectic.sp (Fin r) ℝ) (hXY : X.val = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (q : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) :
    ∃ T₀ : Matrix (Fin 2) (Fin 2) ℝ,
      OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) q (jₓ X) =
        RealPlane.planeTracelessProjection (T₀.map (algebraMap ℝ ℂ)) := by
  let E := centralRealOrdinaryLeviFiberLieEquiv s hs
  let U := jₓ X
  let M := Y.val
  have hM : (centralRealSplitCoordinates s hs U.val).val = M.map (algebraMap ℝ ℂ) := by
    dsimp only [U]
    rw [hjₓ, centralOrdinaryFramePoint_adjoint hs X.val, hXY, symplecticComplexification_tmul, one_smul]
    rfl
  let A := E.symm U
  have hA := centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs A
  rw [show E A = U from E.apply_symm_apply U] at hA
  have hF : centralOrdinaryCompactFiberAssembly s hs A =
      (M.map (algebraMap ℝ ℂ)).toBlocks₁₁ := by
    have h := congrArg (fun Z : LieAlgebra.Symplectic.sp (Fin r) ℂ ↦ Z.val.toBlocks₁₁) hA
    rw [show (centralRealSplitCoordinates s hs U.val).val = _ from hM] at h
    exact h.symm
  let e := (coords).planeIndex q
  let f (i : Fin 2) : Fin r ⊕ Fin r := Sum.inl (e i).val
  let Mq := M.submatrix f f
  have hq : (A q.val).submatrix e e = Mq.map (algebraMap ℝ ℂ) := by
    ext i j
    have he := congrFun (congrFun (centralOrdinaryCompactFiberAssembly_submatrix s hs A q.val)
      (e i)) (e j)
    rw [hF] at he
    exact he.symm
  refine ⟨Mq, ?_⟩
  change RealPlane.planeTracelessProjection ((A q.val).submatrix e e) = _
  rw [hq]

/-- The given product of line characters and discrete planes of
least weight two, in the coordinates of any associated flag. -/
theorem centralOrdinaryFrame_discrete
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : Representations.{0} J.leviPair)
    (S : Finset L)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (e : O ≃ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (jₓ : lemma47OriginalSplitLeviLie r x.val →ₗ⁅ℂ⁆ (G).levi)
    (hjₓ : ∀ X, (jₓ X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val)
    (hinc : ∀ D, jₓ ((lemma47SplitLeviPair x.val).inclusion D) =
      J.leviPair.inclusion (coordinateTangentMap e.toBialgHom D))
    (hadj : ∀ q X, jₓ (atPoint q (lemma47SplitLeviPair x.val).adjoint X) =
      atPoint (q.comp e.toBialgHom.toAlgHom) J.leviPair.adjoint (jₓ X))
    (hBX : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (d : Fin r → ℝ)
    (hd : ∀ p q : Fin r ⊕ Fin r, OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val q ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q)
    (eD : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (heD : eD.comp (lemma47SplitCompactComplexRestriction x.val) = lemma47SplitCompactComplexRestriction d) :
    let Zfr := pairCoordinateTransport J.leviPair (lemma47SplitLeviPair x.val)
      e.toBialgHom jₓ hinc hadj hBX Z
    let Zd := (lemma47AssociatedLeviTransport x.val d hd eD heD).obj Zfr
    LinearDiscreteSeriesPresentation d Zd := by
  let a : (Pℓ) = J.leviPair := hJ.1.symm
  let C := centralLinearLeviCoordinatesAlong s hs hp η hη hlen hform J a
  have hplane : OrdinaryInduction.LinearLeviCoordinates.plane (Fib) J.leviPair C =
      OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords) :=
    funext (centralLinearLeviCoordinatesAlong_plane s hs hp η hη hlen hform J a)
  have hcompact : C.compact = (coords).compact :=
    funext (centralLinearLeviCoordinatesAlong_compact s hs hp η hη hlen hform J a)
  have hR : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) J.leviPair C)
      C.compact (centralOrdinarySubsetSign s hs S) := by
    rw [hplane, hcompact]
    exact R
  exact LinearDiscreteSeriesPresentation.ofTensor _ _ J.leviPair _ _ C (fun _ ↦ 2)
    (fun _ ↦ le_rfl) _ (centralOrdinarySubsetSign_square s hs S) Z hR x.val hd e jₓ
    (centralOrdinaryFrameLie_bijective hs hp η hη hlen hform J x hx jₓ hjₓ)
    (by rw [hplane]; exact centralOrdinaryFrame_realPlane hs hp η hη hlen hform x jₓ hjₓ)
    hinc hadj hBX eD heD (Iso.refl _)

end Planes
end ClassicalFPP.SectionFour
