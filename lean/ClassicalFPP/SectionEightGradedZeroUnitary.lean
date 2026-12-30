import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightGradedCharacter
import ClassicalFPP.SectionEightSplitPairing
import AlgebraicFPP.ScalarTraceUnitarity
import AlgebraicFPP.GroupLikeCompactUnitary

/-! Unitarity of the minimal real induction for the quaternionic orthogonal group at zero. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace DiagonalChamber
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory
open StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)

include T hδ hp in
/-- At zero split exponent the two infinitesimal characters on
the inducing line are conjugate and their sum is the parabolic trace.
Hence normalized induction is unitarizable. -/
theorem graded_zero_unitary (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (γ : PairCharacter L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (t : ℂ) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
      tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
    (hα : ∀ Y : N.parabolicData.parabolic,
      N.lineExponent γ.line γ.coordinate χ Y =
        splitExponent δ (0 : Fin (r+1) → ℝ) (C.axial hd Y.val) + C.residualTrace hd t Y.val) :
    ((N.parameterFunctor χ P.preservesBracket).obj γ.line).IsUnitarizable
      (P.pairCoordinatesConjugation hP) := by
  let Γ := P.pairCoordinatesConjugation hP
  have hreal (k : K.K) : Γ.coordinate.point (K.complexPoints k) = K.complexPoints k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hskew (d) : conj (C.determinantTrace t (P.inclusion (Γ.coordinate.tangent d))) +
      C.determinantTrace t (P.inclusion d) = 0 := by
    rw [hη,hη]
    exact K.groupLike_skew Γ.coordinate hreal η d
  let Z := (N.parameterFunctor χ P.preservesBracket).obj γ.line
  let f := γ.coordinate.toLinearMap.comp (N.parameterEvaluation P.preservesBracket χ γ.line)
  let α := C.inducingDifferential hd T hδ t 0
  have he (X : C.splitParabolic hd) (v : Z.V) :
      f (Z.action X.val v) = α X * f v := by
    let W : N.parabolicData.parabolic := ⟨X.val,by rw [hp]; exact X.property⟩
    rw [show α X = _ from C.inducing_apply hd T hδ t 0 X]
    exact (N.parameter_line P.preservesBracket γ.line γ.coordinate χ W v).trans
      (congrArg (· * f v) (hα W))
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [hp,show P.inclusion.range = P.k from P.range_eq_fixed]
    exact T.split_spans hd hδ
  obtain ⟨u⟩ := P.ordinary_trace_coordinates (C.splitElement hd) (C.real_splitElement hd hr)
    Γ (fun _ ↦ rfl) (T.split_spans hd hδ)
  refine Representations.unitarizable_of_scalar_trace (Z := Z) Γ K.complexPoints K.regular
    K.separating hreal f ?_ (C.splitParabolic hd) u ?_
  · intro v hv
    refine N.line_separates P.preservesBracket γ.line γ.coordinate χ hspan v 0 ?_
    intro k
    rw [map_zero,map_zero,map_zero]
    exact hv k
  intro X
  let Y := C.parabolicConjugate hd Γ (fun _ ↦ rfl) hr X
  refine ⟨α Y,α X,?_,he Y,he X⟩
  have h := C.opposite_trace hd T hδ t 0 Γ (fun _ ↦ rfl) hr hskew X
  rw [neg_zero] at h
  exact h

end DiagonalChamber

end ClassicalFPP.SectionEight
