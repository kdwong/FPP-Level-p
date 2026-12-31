import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalConstant
import AlgebraicFPP.PlaneStationaryInduction
import AlgebraicFPP.PlaneStandardFactors

/-! A fixed inner induction for every ray in a signed chamber. -/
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
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  (D : PlaneFlags P M U r) (ν ξ : Dual ℂ U)

variable {I : Finset (Fin r)} {k : ℂ}
local notation "par" => SignedOrder.line x I
local notation "z₀" => interiorParameter x I

structure Grouped (F : SplitMatrices P r J) (v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C) (k : ℂ)
    (D : PlaneFlags P M U r) (ν ξ : Dual ℂ U)
    (Q : GKCoordinates C W) [Q.Presentation] (a : Grade r) (x : Fin r → ℝ)
    (indices : Finset (Fin r)) where
  I : NormalizedData Q M
  N : NormalizedData P.pairCoordinates Q
  R : FlagRefinement (D.flag a) N I
  flag : IsFlag P v (F.H (interiorParameter x indices)) N
  χ : Ray → PairCharacter N.parabolicData.parabolicPair
  trivial : ∀ t, (χ t).value.val = 1
  exponent : ∀ t X, (χ t).differential X =
    k * κ (F.H (SignedOrder.line x indices t)) X.val
  agree : ∀ t X, (χ t).differential (R.inc X) = (D.character ν ξ a t).differential X

variable (R : IsFlag P u (F.H a.val) (D.flag a))
  (S : NormalizedData P.pairCoordinates Q)
  (hS : IsFlag P v (F.H (interiorParameter x I)) S)
  (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap)
  {f : C →ₐc[ℂ] B} (e : f.comp v = u)
  (hi : ∀ t X, (D.character ν ξ a t).differential X =
    k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H (SignedOrder.line x I t)) X.val)
  (hc : ∀ t, ∃ χ : PairCharacter S.parabolicData.parabolicPair, χ.value.val = 1 ∧
    ∀ X, χ.differential X = k * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H (SignedOrder.line x I t)) X.val)

include R hS ha e hi hc in
theorem group_at_interior (hr : Refines a x I) :
    Nonempty (Grouped F v k D ν ξ Q a x I) := by
  obtain ⟨N,_,⟨L⟩⟩ := F.induce_inside R hS hr.interior ha e
  choose χ hχ he using hc
  exact ⟨N,S,L,hS,χ,hχ,he,fun t X ↦ (he t (L.inc X)).trans (hi t X).symm⟩

#print axioms group_at_interior
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
