import SharedGK.Modules.Basic
import AlgebraicFPP.LeviNegativeIndex
import AlgebraicFPP.VoganIndexInequality
import AlgebraicFPP.CompactTraceIndex

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}
open Representation.IntertwiningMap (toLinearMapl)

/-- The comparison used for the three rows on p. 65. Here $Y$ is the
full Levi correspondent and $ω$ is its relatively small type. Its coordinates
are those of the distinguished factor after tensoring with the lowest lines
of the other factors. The inequality $h_V$ is only the full Levi assertion
in Vogan, Proposition 10.2(b). -/
theorem VoganFactorTransfer.of_levi {X : HC.{0} R.pair}
    {B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ}
    {θ : CompactType A} {F : Factor}
    {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
    [FiniteDimensional ℂ l'] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {Γ' : PairConjugation P'}
    (R' : P'.Presentation) (K : CompactRealization A')
    (hΓ : Γ'.coordinate = CoordinateConjugation.complexification A')
    (J : HC.{0} R'.pair) (τ : CompactType A')
    (H : (inCoordinates (P := P') R' J).InvariantHermitianForm Γ')
    (hJ : Simple J) (hH : H.toForm.Nondegenerate)
    (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (hdata : match F.kind with
      | .real => ResidualSphericalData R' Γ' J τ F 1 Matrix.transpose
      | .quaternionic => ResidualSphericalData R' Γ' J τ F 2 Matrix.adjugate
      | .complex _ => ComplexAdjointSigns R' J H τ F)
    {Aₗ lₗ : Type} [CommRing Aₗ] [HopfAlgebra ℝ Aₗ] [LieRing lₗ] [LieAlgebra ℂ lₗ]
    {Pₗ : GKCoordinates (ℂ ⊗[ℝ] Aₗ) lₗ} {Γₗ : PairConjugation Pₗ}
    (Rₗ : Pₗ.Presentation) (Y : HC.{0} Rₗ.pair)
    (L : (inCoordinates (P := Pₗ) Rₗ Y).InvariantHermitianForm Γₗ)
    (ω : Representation ℂ Rₗ.K (Fin τ.dim → ℂ))
    [FiniteDimensional ℂ (ω.IntertwiningMap Y.obj.compactAction)]
    (hV : ∃ b m,
      IsMultiplicityForm (toLinearMapl ω Y.obj.compactAction) L.toForm b ∧
      IsMultiplicityForm (toLinearMapl (R.action θ.action) X.obj.compactAction) B.toForm m ∧
      (inertia b ⊤).2 ≤ (inertia m ⊤).2)
    {W : Type} [AddCommGroup W] [Module ℂ W] {γ : Representation ℂ Rₗ.K W}
    {D : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (p : Rₗ.K →* R'.K) (χ ψ : Rₗ.K → ℂ) (C : J.obj.V →ₗ[ℂ] W →ₗ[ℂ] Y.obj.V)
    (ht : ∀ k x y, Y.obj.compactAction k (C x y) =
      χ k • C (J.obj.compactAction (p k) x) (γ k y))
    (hw : ∀ k u, ω k u = (χ k * ψ k) • R'.action τ.action (p k) u)
    (w : W) (hline : ∀ k, γ k w = ψ k • w) (hp : 0 < (D w w).re)
    {a : ℝ} (ha : 0 < a)
    (hL : ∀ x y, (L.toForm (C x y) (C x y)).re =
      a * (D y y).re * (H.toForm x x).re) :
    VoganFactorTransfer R X B θ F := by
  obtain ⟨b,m,hb,hm,hq⟩ := hV
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let : Nontrivial (Fin θ.dim → ℂ) := θ.simple.1
  let := finite_compact_copies R θ.action X
  exact .mk R' K hΓ J τ H hJ hH hs hdata
    (negativeIndexAtLeast_of_vogan hb hm hq p χ ψ C ht hw w hline hp ha hL)

#print axioms VoganFactorTransfer.of_levi

end SectionNine
end ClassicalFPP
