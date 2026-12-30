import AlgebraicFPP.SphericalOpposite
import AlgebraicFPP.SphericalInvariant
import AlgebraicFPP.SphericalQuotient
import AlgebraicFPP.SphericalBlock

/-! The spherical quotient pairing in Lemma 9.1. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace SphericalInduction
open RationalComodule SectionTen WithConv
variable (D : SphericalInduction R τ ν d)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "σ₀" => Equiv.refl (Fin (n+1))

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)

local notation "Y" => (D.principal Fin.revPerm)
local notation "X" => (D.principal σ₀)

open CompactMultiplicity
open scoped ComplexConjugate
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K]

/-- The form on the normalized spherical Langlands quotient restricts on
the traceless compact type to a positive scalar times the product of the
rank-one operators. The formula uses only the parabolic transformation
law on the inducing lines, the compact realization and the simple maps. -/
theorem normalized_comparison
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (p : K →* Points (ℂ ⊗[ℝ] A)) (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (Q : LieSubalgebra ℂ l) (t : TraceCoordinates P Q) (χ : Q → ℂ)
    (h₁ : ∀ (U : Q) v,
      E.evaluation Fin.revPerm ((Y).lieAction (Γ.lie U.val) v) =
        conj (χ U) * E.evaluation Fin.revPerm v)
    (h₂ : ∀ (U : Q) w, E.evaluation σ₀ ((X).lieAction U.val w) =
      (LinearMap.trace ℂ Q (LieAlgebra.ad ℂ Q U) - χ U) * E.evaluation σ₀ w)
    (hn : ∀ a c : I, ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ i w, E.diagonal (diagonalUnit (Equiv.swap a c i)) w =
        E.diagonal (diagonalUnit i) (R.action τ.action k w))
    (hf : ∀ σ i, Falls σ i → Nonempty (D.Simple σ i))
    (hC : harishChandra R.pair (D.principal σ₀))
    (q : (⟨D.principal σ₀,hC⟩ : HC.{0} R.pair) ⟶ J)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm (GK.linear q.hom (D.constant σ₀)) (GK.linear q.hom (D.constant σ₀)) = 1)
    (hd : 0 < d) (hν : Antitone ν)
    (hgen : ∀ (v : Diagonal n) (j : Fin τ.dim),
      D.coefficients σ₀ v (Pi.single j 1) ∈
        cyclicSpace (D.principal σ₀).lieAction (D.constant σ₀))
    (U : CompactType A)
    (j : (R.action U.action).IntertwiningMap (D.principal σ₀).compactAction)
    (z : Fin U.dim → ℂ) (hj : j z = D.constant σ₀) :
    ∃ M : SphericalComparison R Γ J U τ ν d, M.form = H := by
  obtain ⟨y,hy,hl,hl',hr,hpos⟩ := exists_biinvariant_positive Γ.coordinate p hc hsep hp
  obtain ⟨e,he⟩ := D.exists_reduced hf Fin.revPerm
  have h₀ := E.integralPairing_constant Γ.coordinate y hy
  refine D.comparison ha hC q H e he (E.integralPairing Γ.coordinate y) (E.fixed σ₀)
    (E.line σ₀) (E.integralPairing_row Γ.coordinate y (fun k ↦ hr (R.pointsEquiv k)))
    (E.integralPairing_lie Γ y p hsep hp hl Q t χ h₁ h₂) (h₀.trans hH.symm)
    hd hν hgen ?_ (E.integralPairing_positive Γ.coordinate y hpos) ?_ U j z hj
  · intro a c i j w
    obtain ⟨k,hk,hs⟩ := hn a c
    exact E.integralPairing_swap Γ.coordinate y hl' a c k hk hs i j w
  · rw [h₀,Complex.one_re]
    exact one_pos

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
