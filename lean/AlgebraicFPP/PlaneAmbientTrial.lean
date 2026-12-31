import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationLifts
import AlgebraicFPP.PlaneWallAction

/-! One pair of compact rows gives all the restricted angular actions. -/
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

/-- The even-row diagram and the odd spin action of a single ambient compact type. -/
structure Trial (F : SplitMatrices P r J) (R : PairedLines (Fin r × Bool) J)
    (τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y) (l : Fin r → ℕ) (j : Fin r) (θ : ℂ) where
  I : Type
  [ifin : Fintype I]
  V : Type
  [vadd : AddCommGroup V]
  [vmod : Module ℂ V]
  X : Type
  [xadd : AddCommGroup X]
  [xmod : Module ℂ X]
  [xfin : FiniteDimensional ℂ X]
  v₀ : V
  row : EvenRow (increment l j) v₀
  e : PairedAxes r I
  Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X
  f : V →ₗ[ℂ] X →ₗ[ℂ] Y
  onto : Function.Surjective (TensorProduct.lift f)
  odd : I ↪ J
  axes : ∀ k, odd (e k) = R.v k
  disjoint : ∀ k t, R.u k ≠ odd t
  E : Fin r → P.k
  K : I → I → P.k
  hE : ∀ i, F.L (E i).val = skewUnit (R.u (i,true)) (R.u (i,false))
  hK : ∀ a b, a ≠ b → F.L (K a b).val = skewUnit (odd b) (odd a)
  H : Fin r → End ℂ V
  torus : row.HasTorus H
  square : θ * θ = -1
  even : ∀ i v s, P.compactRationalAction τ (E i) (f v s) = (-θ/2) • f (H i v) s
  spin : ∀ a b, a ≠ b → ∀ v s, P.compactRationalAction τ (K a b) (f v s) = f v (planeJ Φ a b s)

attribute [instance] Trial.ifin Trial.vadd Trial.vmod Trial.xadd Trial.xmod Trial.xfin

namespace Trial
variable {F : SplitMatrices P r J} {R : PairedLines (Fin r × Bool) J}
  {τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y} {l : Fin r → ℕ} {j i : Fin r} {θ : ℂ}
  (D : Trial F R τ l j θ)

def rotation (i : Fin r) : P.k := paired D.e D.E D.K θ i

theorem matrix (i : Fin r) : F.L (D.rotation i).val = θ • R.circle i :=
  OrthogonalPlanes.paired_matrix D.e D.odd D.axes D.E D.K D.hE D.hK θ i

theorem law : RotationLaw D.row D.e D.f D.Φ θ (fun i ↦ P.compactRationalAction τ (D.rotation i)) :=
  paired_rotation D.row D.e D.f (P.compactRationalAction τ) D.square D.even D.spin D.torus

include D in
theorem weights : WeightSpan l j (fun i ↦ P.compactRationalAction τ (D.rotation i)) :=
  paired_weights D.row D.e D.f (P.compactRationalAction τ) D.square D.even D.spin D.torus D.onto

#print axioms matrix
#print axioms law
#print axioms weights
end Trial
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
