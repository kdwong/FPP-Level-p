import AlgebraicFPP.SpinEndBasis
import AlgebraicFPP.SpinAngularBasis
import AlgebraicFPP.SignatureLinePlanes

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

/-- Every allowed type admits a basis of simultaneous-circle weight vectors. -/
theorem signature_line_decomposition {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
    (h : SpinLinePlanes P hθ f μ allowed) :
    ∀ τ, allowed τ → LineDecomposition (D₀) τ := by
  obtain ⟨V,g,m,hV,r,σ,hr,⟨F,G,z,w,_,_,_,hσ⟩,rfl⟩ := h
  intro τ hτ
  exact lineDecomposition_of_tensor (D₀) r
    (fun p q ↦ hr.spectrum (derivative_smallRow n c) (vectorGenerator_angular p q))
    (fun p q ↦ hσ.spectrum (derivative_spin_rows F G (-z) w)
      (spinGenerator_angular F G (-z) w p q)) hτ

/-- On a coordinate circle of the longer row the short root sees
only the weights $\frac12$ and $-\frac12$. -/
theorem signature_end_decomposition {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
    (h : SpinLinePlanes P hθ f μ allowed) :
    ∀ τ, allowed τ → EndDecomposition (D₀) τ := by
  obtain ⟨V,g,m,hV,r,σ,hr,⟨F,G,z,w,_,_,_,hσ⟩,rfl⟩ := h
  intro τ hτ
  exact endDecomposition_of_tensor (D₀) r
    (fun p ↦ hr.end_spectrum (derivative_smallRow n c) (vector_end_spectrum p))
    (fun p ↦ hσ.end_spectrum (derivative_spin_rows F G (-z) w)
      (spin_end_spectrum F G (-z) w p)) hτ

end ClassicalFPP.SectionSix
