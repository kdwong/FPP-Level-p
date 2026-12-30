import AlgebraicFPP.SignatureLinePlanes
import AlgebraicFPP.AngularTensorSpectrum

/-! The angular bound in the proof of Lemma 7.1. -/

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
variable {n c : ℕ}
variable (f : RealFrame (CompactRowIndex (Fin ε) (Fin a))
    (CompactRowIndex (Fin δ) (Fin b)) n c)
local notation "D₀" => signaturePlane P hθ f
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule

private local instance (m : ℕ) : Module.Finite ℂ (standardSpace (Fin m)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin m) / 2))).ExteriorAlgebra

/-- All angular eigenvalues of the lowest type and of every constituent
of the detecting tensor are integers of absolute value at most two. -/
theorem signature_line_weights {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
    (h : SpinLinePlanes P hθ f μ allowed) :
    HasLineWeights (D₀) μ ∧ ∀ τ, allowed τ → HasLineWeights (D₀) τ := by
  obtain ⟨V,g,m,hV,r,σ,hr,⟨F,G,z,w,_,_,hμ,hσ⟩,rfl⟩ := h
  constructor
  · exact hasLineWeights_of_angular (D₀) (fun p q ↦
      hμ.spectrum (derivative_spin_rows F G z w) (spinGenerator_angular F G z w p q))
  intro τ hτ
  exact hasLineWeights_of_tensor (D₀) r
    (fun p q ↦ hr.spectrum (derivative_smallRow n c) (vectorGenerator_angular p q))
    (fun p q ↦ hσ.spectrum (derivative_spin_rows F G (-z) w)
      (spinGenerator_angular F G (-z) w p q)) hτ

end ClassicalFPP.SectionSix
