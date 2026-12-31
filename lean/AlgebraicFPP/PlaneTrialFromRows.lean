import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAmbientTrial
import AlgebraicFPP.PlaneCompactFactors

/-! The compact angular action on the target of the raising map. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


namespace SplitMatrices
open Axes PlaneEnd CompactPlane SpinClifford PlaneInduction
variable [P.pairCoordinates.Presentation]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]


variable [FiniteDimensional ℂ Y] {I T : Type} [Fintype T]
   (F : SplitMatrices P r J) (R : PairedLines (Fin r × Bool) J)
   {τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y} {l : Fin r → ℕ} {j : Fin r}
   {N : I → I → P.k} {K : T → T → P.k} {E : Fin r → P.k}

def trialFromRows
    (U : CompactFactors (P.compactRationalAction τ) N K E (increment l j))
    (odd : T ↪ J) (e : PairedAxes r T)
    (he : ∀ k, odd (e k) = R.v k)
    (hd : ∀ k t, R.u k ≠ odd t)
    (hE : ∀ i, F.L (E i).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a b, a ≠ b → F.L (K a b).val = skewUnit (odd b) (odd a)) :
    Trial F R τ l j Complex.I where
  I := T
  V := U.first
  X := U.second
  v₀ := ⟨U.u,TwoRows.self_mem _ _⟩
  row := U.row
  e := e
  Φ := U.Φ
  f := U.basis
  onto := U.product.2
  odd := odd
  axes := he
  disjoint := hd
  E := E
  K := K
  hE := hE
  hK := hK
  H := U.H
  torus := U.torus
  square := Complex.I_mul_I
  even := U.rotate
  spin := U.spinor

end SplitMatrices
end ClassicalFPP.OrdinaryGrading
