import AlgebraicFPP.SpinLineAction
import AlgebraicFPP.SignatureLinePlanes
import AlgebraicFPP.SignaturePlaneAction

/-! Simultaneous spin, vector and adjoint actions for the given signature group. -/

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

variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A₀)
local notation "J₀" => signatureRealTensor P hθ f.rectangle

theorem signature_line_action (hP : P.AdjointDefinedOverReal)
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
    (h : SpinLinePlanes P hθ f μ allowed) :
    SpinLineAction (P := P) K (J₀) μ allowed := by
  obtain ⟨V,g,m,hV,r,σ,hr,⟨F,G,z,w,hz,hw,hμ,hσ⟩,he⟩ := h
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨Ω,h₁,h₂,h₃,j,hj⟩ := simultaneous_spin_rows K (D₀) hc
    (signaturePlane_span P hθ f) (signaturePlane_real P hθ f hP) P.adjoint hμ hσ hr
    (P.p.subtype.comp (J₀).toLinearMap) (signatureFrame_derivative P hθ f)
  exact ⟨V,g,m,hV,r,σ,F,G,z,w,Ω,hz,hw,he,h₁,h₂,h₃,j,hj⟩

end ClassicalFPP.SectionSix
