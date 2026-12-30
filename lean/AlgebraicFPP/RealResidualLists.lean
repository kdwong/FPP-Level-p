import SharedGK.Modules.Basic
import AlgebraicFPP.RealStandardParameters
import AlgebraicFPP.RealAngularCharacter
import AlgebraicFPP.RestrictedStandardPlanes

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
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
local notation "E₀" => ambientPresentation P ha

variable (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
  (hn : 2 ≤ m+1 ∨ odd = true) (hN : N = 2*(m+1) + odd.toNat)
  (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
  (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
  (X : HC.{0} (ambient P ha)) (hX : Simple X)
  {δ : CompactType A₀} {μ : Fin N → ℕ} (hm : Admissible N μ)
  (hl : D.IsLowest (Representations.coaction (P := P.pairCoordinates)
    (R := E₀) X.obj) δ)
  (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
  (η : M.fullCartan.DominantRealParameter)

/-- The real standard series of Section 9.3. The chosen module is
an irreducible quotient with the indicated Langlands parameters.
On the disconnected group both determinant parities are allowed. -/
def RealStandardSpectrum (Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop)
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair) : Prop :=
  letI := ambientPresentation P ha
  ∃ u : Fin (N - column μ 2) → ℝ,
    M.HasInducingSpectrum hD hn hN hm ha K hP hk X u ∧
    (∃ Y : GK.{0} R.pair, Std (realBlockParameters μ u) Y ∧ ∃ p : Y ⟶ Z.obj, Epi p) ∧
    HasAngularFactors (realDegrees μ) realKind u (fun k F ↦
    ∀ B : (inCoordinates R Z).InvariantHermitianForm G.conjugation, B.toForm.Nondegenerate →
      (∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re) →
      ∀ τ, RealChange μ F (decide (k.val = 1)) τ →
        VoganFactorTransfer R Z B (T.label τ) F)

/-- The equality of the parity lists in the two-summand case is
a consequence of uniqueness of the Langlands parameters. -/
theorem RealStandardSpectrum.hermitian {Std : Multiset (ℕ × ℝ) → GK.{0} R.pair → Prop}
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (Z : HC.{0} R.pair)
    (f : Representation.IntertwiningMap (Z.obj.compactAction.comp G.cover.i) X.obj.compactAction)
    (hlie : ∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (G.cover.p x) (f v))
    (hplane : ∀ h : odd = false,
      PlaneRestrictionFormula (R := E₀) (h ▸ M : Matrices D (m+1) false) G.cover Std)
    (hs : Simple Z) (hu : UniqueRealQuotients Std G.cover.cosets.det)
    (h : RealStandardSpectrum R ha M hD hn hN K hP hk T X hm Std G Z) :
    HermitianSpectralTransfer R ha M hD hn hN K hP hk T X hm G Z f := by
  letI := ambientPresentation P ha
  obtain ⟨u,ht,⟨Y,hY,p,hp⟩,hv⟩ := h
  refine ⟨u,ht,UniqueRealQuotients.equal_lists G.cover hu hY hs p hp,hv,?_⟩
  intro he hb hres
  have hn' : N = 2*(m+1) := by rw [hN,he]; rfl
  have hY' := (hplane he).of_equal_lists hm hn' (by omega) hY hres
  exact hY'.summand p hp f hlie hb

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
