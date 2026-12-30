import AlgebraicFPP.SphericalStandard
import AlgebraicFPP.SphericalSigns
import AlgebraicFPP.SphericalSimpleIntegral
import AlgebraicFPP.SphericalVector

/-! Opposite signs for the spherical Langlands quotient in Lemma 9.1. -/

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

open SectionFour SectionFive

/-- If two adjacent real exponents of a Hermitian spherical quotient
differ by more than the real root multiplicity, there are vectors of
opposite signs in the trivial and the traceless compact types. -/
theorem spherical_signs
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
    (hf : ∀ σ i, Falls σ i → Nonempty (E.RankOneIntegral σ i))
    (hC : harishChandra R.pair (D.principal σ₀))
    (q : (⟨D.principal σ₀,hC⟩ : HC.{0} R.pair) ⟶ J) (hq : Function.Surjective (GK.linear q.hom))
    (hmax : ∀ M : Submodule
      (jointActionAlgebra (D.principal σ₀).compactAction (D.principal σ₀).lieAction)
        (D.principal σ₀).V, IsCoatom M →
        M.restrictScalars ℂ = LinearMap.ker (GK.linear q.hom))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hd : 0 < d) (hν : Antitone ν)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) (i : Fin n) (hi : d < ν i.castSucc - ν i.succ) :
    ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
      ∃ v : τ.isotypic (inCoordinates R J).coaction,
      (H.toForm u u).re * (H.toForm v v).re < 0 := by
  obtain ⟨M,r,_,he⟩ := E.standard_comparison Γ p hc hsep hp Q t χ h₁ h₂ hn hf hC q hq hmax hs
    H hH hd hν
  exact M.signs_of_scale H he hw hν i hi

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
