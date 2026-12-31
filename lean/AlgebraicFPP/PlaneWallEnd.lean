import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallCoordinates
import AlgebraicFPP.PlaneOperatorInStages
import AlgebraicFPP.PlaneOrthogonalEquiv
import AlgebraicFPP.PlaneLeadingEnd

/-! The zero level of one wall contains one plane and the unpaired odd axes. -/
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
variable {F : SplitMatrices P r J}
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

local notation "u" => rationalStabilizerRestriction P.adjoint
local notation "M" => splitLevi P
local notation "G₀" Y:arg => SRV.elementCentralizer Y
local notation "L₁" Y:arg => F.L.comp (G₀ Y).incl
local notation "B₁" Y:arg => rationalStabilizerCoordinate P.adjoint Y
variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hr : P.AdjointDefinedOverReal) {c : Grade r} {a b : Grade r}
  [pr : (splitLevi P (F.H c.val)).Presentation]
  {p q : Fin r ⊕ Fin r} {z d : Fin r → ℝ}
  [pt : (splitLevi P (F.H z)).Presentation]
  {N N' : NormalizedData P.pairCoordinates (splitLevi P (F.H c.val))}
  {O : NormalizedData P.pairCoordinates (splitLevi P (F.H z))}
  {Z : Representations.{0} (splitLevi P (F.H c.val))}
  {ν : PairCharacter N.parabolicData.parabolicPair}
  {χ : PairCharacter O.parabolicData.parabolicPair}
  {Θ : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
  {θ u₀ : ℂ}
  (W : OrthogonalPlanes F R Θ)
  (hθ : CartanEquivariant P)
  (T : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H c.val)))
  (hc : ∀ n, F.L ((splitLevi P (F.H c.val)).inclusion (T n)).val = θ • R.circle n)

namespace RelativeSide
open PlaneRotation PairedLines PlaneInduction Representations CompactPlane Wall
variable {l : Fin r → ℕ} {j i k : Fin r} {x : Fin r → ℝ} {h y t : ℝ} {m : ℕ}

open PlaneEnd SpinClifford Axes
local notation "δ" c:arg r₀:arg => rowAction c (tangentFunctional _ r₀)
variable {I : Type} [Fintype I] {X Y V : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    {v₀ : V}
    (C : EvenRow (increment l j) v₀) (e : PairedAxes r I)
    (p₀ : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    (odd : I ↪ J)
    (A₁ : AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H z)))
    (K₁ : I → I → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (F.H z)))
    (τ : TauCeti.Comodule ℂ (rationalStabilizerCoordinate P.adjoint (F.H z)) Y)


include W hθ hc in
theorem at_end (U : RelativeSide F (Pi.single i 1) (y:ℂ) Z pt.preservesBracket ν χ)
    {J₁ : Representations.{0} (M (F.H z))}
    (f : (U.inner.parameterFunctor U.parameter pt.preservesBracket).obj Z ⟶ J₁)
    (hs : Point a b (.inr i) (.inl i) z)
    (hrank : Fintype.card J + 1 = 4*r + 2*m) (hodd : Fintype.card I + 1 = 2*r + 2*m)
    (he : ∀ k, odd (e k) = R.v k)
    (hdis : ∀ k t, R.u k ≠ odd t)
    (hE : F.L ((M (F.H z)).inclusion A₁).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a ∈ endAxes e i, ∀ t ∈ endAxes e i, a ≠ t →
      F.L ((M (F.H z)).inclusion (K₁ a t)).val = skewUnit (odd t) (odd a))
    (hθ' : θ * θ = -1) (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*m+1)
    (hy : (l i:ℝ)/2 < y)
    (hf : Function.Surjective (TensorProduct.lift p₀))
    (h : RotationLaw C e p₀ Φ θ (fun n ↦ δ τ (U.inner.parabolicData.compact.tangent (T n))))
    (hr : ∀ w₀, ∀ v ∈ C.space w₀, Row Φ (endAxes e i) (δ τ A₁) (fun a t ↦ δ τ (K₁ a t))
      θ ((w₀ i:ℂ)/2) (p₀ v))
    (hS : Strings l (fun n ↦ Z.action ((M (F.H c.val)).inclusion (T n))))
    (hZ : ∀ (Y : G₀ (F.H c.val)) (v : Fin r → ℝ), Y.val = F.H v → Z.action Y = 0)
    (hir : Z.IsIrreducible)
    (hsup : WeightSpan l j (fun n ↦ δ τ (U.inner.parabolicData.compact.tangent (T n))))
    (hmin : PlaneEnd.LowestAction (U.inner.parabolicData.compact.tangent ∘ T) f
      ((M (F.H z)).inclusion A₁) (fun s t ↦ (M (F.H z)).inclusion (K₁ s t)) Φ (endAxes e i) θ m i) :
    Detects τ f := by
  obtain ⟨S⟩ := W.signed
  obtain ⟨C₀,E⟩ := rotations W hθ T hc U
  have hn : (y:ℂ) ≠ (l i:ℂ)/2 := by
    intro e
    exact hy.ne' (Complex.ofReal_injective (e.trans (by simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast])))
  exact PlaneEnd.end_at_wall U.inner pt.preservesBracket U.parameter Z C e p₀ T U.H f
    A₁ K₁ τ W.skewEquiv (G₀ (F.H z)).incl (F.H z) R odd i S.symm S.invol
    Subtype.val_injective (OrthogonalPlanes.centralizer_range (F := F) z) hs.end_level.1
    (W.grade z) (U.matrix.trans (W.unit_matrix i)) hrank hodd he hdis hE hK hθ' hl hu hn hf h hr hS
    U.meets U.positive (hZ _ _ U.retract) U.height U.trivial hir hsup S C₀ E U.lifts
    (isolated_regular c) hs.end_level.2
    (PlaneEnd.minimum_action U.inner pt.preservesBracket U.parameter Z e T f A₁ K₁
      U.meets U.trivial hS hmin)

#print axioms at_end
end RelativeSide
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
