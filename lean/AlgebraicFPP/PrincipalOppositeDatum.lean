import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalOddRank
import AlgebraicFPP.PrincipalTwistOrbit
import AlgebraicFPP.PrincipalReversal

/-! Conjugacy of the tempered part and the continuous character in odd split rank. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
open WithConv Representations
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]

variable (K : ABPTV.CompactRealization A) (V₀ : Representations.{0} Q)

/-- The element k identifies the Cartan conjugate of the inducing
module with the inducing module on the full, possibly disconnected Levi. -/
def MatchesCartan (v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C) (k : K.K) : Prop :=
  ∃ e : V₀.V ≃ₗ[ℂ] V₀.V,
    (∀ Y : W, ∃ T : W, T.val =
      atPoint (K.complexPoints k).ofConv P.adjoint (complexificationLieEquiv P.theta Y.val) ∧
      ∀ w, e (V₀.action Y w) = V₀.action T (e w)) ∧
    ∀ a : C →ₐ[ℂ] ℂ, ∃ b : C →ₐ[ℂ] ℂ,
      toConv (b.comp v.toAlgHom) * K.complexPoints k =
        K.complexPoints k * toConv (a.comp v.toAlgHom) ∧
      ∀ w, e (atPoint a V₀.coaction w) = atPoint b V₀.coaction (e w)

def OppositeDatum (v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C) (y : Fin r → ℝ) : Prop :=
  ∃ k : K.K, atPoint (K.complexPoints k).ofConv P.adjoint (F.H y) = -F.H y ∧
    MatchesCartan (P := P) K V₀ v k

variable {F K V₀}
theorem OppositeDatum.along {I : Finset (Fin r)} {x : Fin r → ℝ}
    (h : OppositeDatum F K V₀ v x) (m : LineMotion 0 x I) (hr : r % 2 = 1) (t : Ray) :
    OppositeDatum F K V₀ v (SignedOrder.line x I t) := by
  obtain ⟨k,hk,hu⟩ := h
  exact ⟨k,F.reverse _ hk (odd_reversal m hr t),hu⟩

#print axioms OppositeDatum.along
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
