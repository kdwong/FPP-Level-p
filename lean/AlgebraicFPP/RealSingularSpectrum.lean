import SharedGK.Modules.Basic
import AlgebraicFPP.RealParityObstruction

/-! Section 9.3. The original condition on the whole inducing
spectrum cannot hold for a regular character in the two odd rows case. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 560000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
  (hn : 2 ≤ m+1 ∨ odd = true) (hN : N = 2*(m+1) + odd.toNat)
  (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
  (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
  (X : HC.{0} (ambient P ha)) (hX : Simple X)
  {μ : Fin N → ℕ} (hm : Admissible N μ)
  (η : M.fullCartan.DominantRealParameter)

open private ClassicalFPP.pairing_weyl from ClassicalFPP.DominantCharacter

include hX in
/-- If there are no discrete planes and both real sign characters
have odd multiplicity, the spectrum required before the reflection
test in the original real hypothesis is singular. -/
theorem RealStandardSpectrum.singular_of_odd_rows
    {Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop}
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hl : ∀ i, μ i ≤ 1)
    (he : Odd (evenCount μ)) (ho : Odd (oddCount μ))
    (h : RealStandardSpectrum R ha M hD hn hN K hP hk T X hm Std G Z) :
    ∃ α, η.pairCoroot α = 0 := by
  letI := ambientPresentation P ha
  obtain ⟨u,⟨ξ,⟨π,_,hξ⟩,hind⟩,_,hf⟩ := h
  obtain ⟨i,j,hij,hi,hj⟩ := repeated_residual_zero hN hm hf he ho
  obtain ⟨α,hα⟩ := M.fullCoordinates.differences (π i) (π j) (π.injective.ne hij)
  have hz := hξ α (π i) (π j) (π.injective.ne hij) hα
  simp only [Function.comp_apply,Equiv.symm_apply_apply,hi,hj,sub_self] at hz
  have hp : ¬ ∃ i, 1 < planeRow hN μ i := by
    rintro ⟨i,hi⟩
    exact not_lt_of_ge (show planeRow hN μ i ≤ 1 by
      unfold planeRow
      exact_mod_cast hl _) hi
  rw [dif_neg hp] at hind
  letI : Nontrivial X.obj.V := ((inCoordinates_simple (ambientPresentation P ha) X).mp hX).1
  obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
  have heq : M.fullCartan.centralCharacter ξ = η.centralCharacter :=
    AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hind z v).symm.trans (hχ z v))
  obtain ⟨w,hw⟩ := (M.fullCartan.centralCharacter_eq_iff ξ η.val.val).mp heq
  obtain ⟨β,rfl⟩ := (M.fullCartan.rootSystem.weylGroupToPerm w).surjective α
  have hc : M.fullCartan.rootSystem.coroot' β η.val.val = (η.pairCoroot β : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans M.fullCartan.rootSystem ℝ ℤ
    exact (M.fullCartan.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ η.val
      (M.fullCartan.realRootSystem.coroot β)).symm
  rw [hw,ClassicalFPP.pairing_weyl,hc] at hz
  exact ⟨β,Complex.ofReal_eq_zero.mp hz⟩

#print axioms RealStandardSpectrum.singular_of_odd_rows

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
