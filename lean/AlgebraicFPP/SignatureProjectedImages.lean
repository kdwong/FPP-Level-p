import AlgebraicFPP.SpinPrincipalInput
import AlgebraicFPP.SignatureLineWeights
import AlgebraicFPP.SignatureEndWeights
import AlgebraicFPP.SignatureLineAction
import AlgebraicFPP.SignatureSplitElement

/-! Ordinary spin images in a fixed real frame of the signature group. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))

open SectionSeven.Axes
variable {c d : ℕ}
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
  (y : Fin c → ℝ)
open OrdinaryGrading CategoryTheory
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "Z₀" => fun i : Fin c ↦ (y i : ℂ)
local notation "H₀" => ((J₀) (pairedElement (firstAxes c d) (Z₀))).val
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "U₀" => signaturePlane P hθ f

/-- The ordinary images are requested only at a regular grading which
orders the given exponents. The ordering of the real axes is fixed before
the compact constituents of the detecting tensor are chosen. -/
def ProjectedSpinImages (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (x : Fin c → ℝ) (I : Finset (Fin c)) (allowed : CompactType A₀ → Prop) : Prop :=
  ∀ (hr : complexificationConjugation (g₀) (H₀) = H₀)
    (hp : complexificationLieEquiv P.theta (H₀) = -(H₀))
    (T : PositiveCartan (ℂ ⊗[ℝ] g₀)) (ht : T.positiveElement.val = H₀),
    letI := splitLeviPresentation P (H₀) K hP hr
    SpinPrincipalImages (I := I) (H₀) K hP hr hp (J₀) T ht (U₀) X μ ε δ x y allowed

theorem line_data_of_projected (hd : d ≤ 1)
    (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (hc : ∀ z : ℂ ⊗[ℝ] A₀, z*z = z → z = 0 ∨ z = 1)
    {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hχ : ∃ T : PositiveCartan (ℂ ⊗[ℝ] g₀),
      T.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    {x : Fin c → ℝ} {I : Finset (Fin c)} {allowed : CompactType A₀ → Prop}
    (hI : LineMotion d x I) (hord : ∀ i j, x i < x j → y i < y j)
    (hframe : SpinLinePlanes P hθ f μ allowed)
    (h : ProjectedSpinImages P hθ K hP f y X μ x I allowed) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  obtain ⟨hr,hp,T,ht⟩ := real_tensor_frame_chamber_of_order P hθ y hy hi hd f
  letI := splitLeviPresentation P (H₀) K hP hr
  exact ordinaryLineData_of_projected (H₀) K hP hr hp (J₀) T ht (U₀)
    (real_tensor_frame_centralizer P hθ y hy hi hd f)
    (signatureRealTensor_real P hθ f.rectangle) hχ hX ho
    (signature_line_action P hθ f K hP hc hframe) y rfl hy hi hord
    (signature_line_weights P hθ f hframe).2 (signature_end_weights P hθ f hframe).2
    hd hI (h hr hp T ht)

end ClassicalFPP.SectionSix
