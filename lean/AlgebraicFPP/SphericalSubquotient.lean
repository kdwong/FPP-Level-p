import AlgebraicFPP.SubquotientCharacterLift
import AlgebraicFPP.SphericalStandard
import AlgebraicFPP.SphericalRestrictedComparison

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

/-- Comparison on a spherical subquotient. It suffices to realize the
traceless matrix coefficients in the Lie span of the constant function.
Neither uniqueness of a maximal submodule of the full induced module
nor generation of that module by its constant vector is assumed. -/
theorem subquotient_comparison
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
    (hA : R.pair.group.FiniteMultiplicities (D.principal σ₀).compactAction)
    (hsub : J.obj.IsSubquotient (D.principal σ₀))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (hgen : ∀ (v : Diagonal n) (w : Fin τ.dim → ℂ), D.coefficients σ₀ v w ∈
      cyclicSpace (D.principal σ₀).lieAction (D.constant σ₀))
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hd : 0 < d) (hν : Antitone ν) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      ∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  have ha := CompactHecke.isLinearlyReductive_of_compactPoints p hc hsep
  obtain ⟨C,j,q,u,hj,hq,hu,hne⟩ := admissible_character_lift R ha hA hsub
    (fun _ ↦ 1) (D.constant σ₀)
    (by simpa only [one_smul] using E.line σ₀) (by simpa only [one_smul] using hs)
  obtain ⟨hk,hline⟩ := D.fixed_line_of_embedding j hj u hu (E.fixed σ₀) (E.line σ₀)
  have hne' := fixed_quotient_norm_ne_zero R ha q hq H hH u hk hline hne
  obtain ⟨r,hr,_⟩ := unique_real_normalization R H _ hne'
  have hr' : r ≠ 0 := by
    intro hr'
    rw [pairFormRealScale_apply,hr',Complex.ofReal_zero,zero_mul] at hr
    exact zero_ne_one hr
  obtain ⟨f,hf'⟩ := trivial_intertwiner R _ _ hk
  obtain ⟨y,hy,hl,hl',hright,hpos⟩ := exists_biinvariant_positive Γ.coordinate p hc hsep hp
  obtain ⟨e,he⟩ := D.exists_reduced
    (fun σ i hi ↦ E.has_simple σ i (hf σ i hi)) Fin.revPerm
  have h₀ := E.integralPairing_constant Γ.coordinate y hy
  suffices h : ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      M.form = pairFormRealScale H r by
    obtain ⟨M,hM⟩ := h
    exact ⟨M,r,hr',hM⟩
  refine D.restricted_comparison ha j hj u hu q (pairFormRealScale H r) e he
    (E.integralPairing Γ.coordinate y) (E.fixed σ₀)
    (E.line σ₀) (E.integralPairing_row Γ.coordinate y (fun k ↦ hright (R.pointsEquiv k)))
    (E.integralPairing_lie Γ y p hsep hp hl Q t χ h₁ h₂) (h₀.trans hr.symm)
    hd hν hgen ?_ (E.integralPairing_positive Γ.coordinate y hpos) ?_
    (trivialRationalCompactType A) f _ hf'
  · intro a c i j w
    obtain ⟨k,hk,hs⟩ := hn a c
    exact E.integralPairing_swap Γ.coordinate y hl' a c k hk hs i j w
  · rw [h₀,Complex.one_re]
    exact one_pos

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP

