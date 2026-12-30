import AlgebraicFPP.SphericalNormalization
import AlgebraicFPP.SphericalSimpleIntegral
import AlgebraicFPP.SphericalVector

/-! The normalized comparison on a spherical standard quotient. -/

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

/-- For a spherical standard quotient, no normalization of the given
form, cyclicity hypothesis, or a priori trace formula is required.
The normalization is induced by the image of the constant function. -/
theorem standard_comparison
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
    (hH : H.toForm.Nondegenerate) (hd : 0 < d) (hν : Antitone ν) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      ∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  have ha := CompactHecke.isLinearlyReductive_of_compactPoints p hc hsep
  obtain ⟨hne,hgen⟩ := spherical_standard_generator R ha q hq hmax hs
    (D.constant σ₀) (E.fixed σ₀) (E.line σ₀)
  have hu := fixed_quotient_norm_ne_zero R ha q hq H hH
    (D.constant σ₀) (E.fixed σ₀) (E.line σ₀) hne
  obtain ⟨r,hr,_⟩ := unique_real_normalization R H _ hu
  have hr' : r ≠ 0 := by
    intro hr'
    rw [pairFormRealScale_apply,hr',Complex.ofReal_zero,zero_mul] at hr
    exact zero_ne_one hr
  obtain ⟨j,hj⟩ := trivial_intertwiner R ⟨D.principal σ₀,hC⟩ (D.constant σ₀) (E.fixed σ₀)
  obtain ⟨M,hM⟩ := E.normalized_comparison Γ ha p hc hsep hp Q t χ h₁ h₂ hn
    (fun σ i hi ↦ E.has_simple σ i (hf σ i hi)) hC q (pairFormRealScale H r) hr hd hν
    (fun v i ↦ by rw [hgen]; trivial) (trivialRationalCompactType A) j _ hj
  exact ⟨M,r,hr',hM⟩

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
