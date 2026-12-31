import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAmbientTrial

/-! The same trial rows in every compact realization in stages. -/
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
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable {F : SplitMatrices P r J}

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a b : Grade r} {N : NormalizedData P.pairCoordinates M}


    {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
    {z d : Fin r → ℝ} {p q : Fin r ⊕ Fin r}
    {f : C →ₐc[ℂ] B} {I : NormalizedData Q M}



local notation "κ" => killingForm ℂ (G)
variable {O : NormalizedData P.pairCoordinates Q} {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
    (S : IsFlag P v (F.H z) O)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) Y}
open PlaneInduction TauCeti.Comodule PlaneEnd CompactPlane SpinClifford Axes

namespace Trial
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
variable {R : PairedLines (Fin r × Bool) J}
  {l : Fin r → ℕ} {j i : Fin r} {θ : ℂ}
  (D : Trial F R τ l j θ)
  {Z : Representations.{0} M} {ht : EnvelopingCoaction.PreservesBracket Q.adjoint}
  {ν : PairCharacter N.parabolicData.parabolicPair} {χ : PairCharacter O.parabolicData.parabolicPair}
  {u₀ : ℂ} (U : RelativeSide F d u₀ Z ht ν χ)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
  (hc : ∀ n, F.L (M.inclusion (T n)).val = θ • R.circle n)
local notation "δ" => fun n ↦ rowAction (restricted τ O) (tangentFunctional C n)
local notation "rot" => fun n ↦ (δ) (U.inner.parabolicData.compact.tangent (T n))

include S hc D
theorem restricted_rotations :
    (rot) = fun i ↦ P.compactRationalAction τ (D.rotation i) :=
  funext fun i ↦ relative_k S τ U (T i) _ ((hc i).trans (D.matrix i).symm)

theorem restricted_weights : WeightSpan l j (rot) := by
  rw [restricted_rotations S D U T hc]
  exact D.weights

theorem restricted_law : RotationLaw D.row D.e D.f D.Φ θ (rot) := by
  rw [restricted_rotations S D U T hc]
  exact D.law

omit hc in
theorem restricted_row
    (A₁ : AlgebraicGroupLieAlgebra ℂ C) (K₁ : D.I → D.I → AlgebraicGroupLieAlgebra ℂ C)
    (hE : (Q.inclusion A₁).val = (D.E i).val)
    (hK : ∀ s ∈ endAxes D.e i, ∀ t ∈ endAxes D.e i, s ≠ t → (Q.inclusion (K₁ s t)).val = (D.K s t).val)
    (m : Fin r → ℤ) (u₀ : D.V) (hu : u₀ ∈ D.row.space m) :
    Row D.Φ (endAxes D.e i) ((δ) A₁) (fun s t ↦ (δ) (K₁ s t))
      θ ((m i:ℂ)/2) (D.f u₀) := by
  have h := paired_row D.row D.e D.f (P.compactRationalAction τ) D.even D.spin D.torus i m u₀ hu
  refine ⟨fun s ↦ ?_,fun a ha b hb hab s ↦ ?_⟩
  · exact (LinearMap.congr_fun (restricted_k S τ _ _ (congrArg F.L hE)) _).trans (h.even _)
  exact (LinearMap.congr_fun (restricted_k S τ (K₁ a b) (D.K a b)
    (congrArg F.L (hK a ha b hb hab))) _).trans (h.odd a ha b hb hab s)

#print axioms restricted_weights
#print axioms restricted_law
#print axioms restricted_row
end Trial
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
