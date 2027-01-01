import SharedGK.Modules.Basic
import AlgebraicFPP.GeneralLinearFirstLevel
import AlgebraicFPP.RealSelectedTransfer

/-! Proposition 9.2 in the absence of discrete planes. The argument with
the separating function applies to the full orthogonal group, including
the case of two real coordinates. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine

open Matrix SectionSix SectionNine.TypeBD Rows TypeC TypeBD.Matrices

variable {A l W : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  {γ : PairConjugation S}

/-- For a sum of real character parameters the separating function of
§9.2 would vanish in every coordinate if both parity factors satisfied
their spherical bounds. Thus one parity factor supplies the desired type.
The compact root system need not be nonempty. -/
theorem proposition92_real_lines {N n m : ℕ} {odd : Bool}
    (hN : N = 2*n + odd.toNat) {μ : Fin N → ℕ} (hm : Admissible N μ)
    (hz : column μ 2 = 0) (T : OrthogonalTypes R σ N)
    (Z : HC.{0} R.pair) (B : (inCoordinates R Z).InvariantHermitianForm γ)
    (hB : B.toForm.Nondegenerate)
    (hp : ∃ v ∈ (T.label μ).isotypic (inCoordinates R Z).coaction, 0 < (B.toForm v v).re)
    {u : Fin (N - column μ 2) → ℝ} {Y : FullLevi}
    (hY : Y.Factors R Z (T.label μ) γ (realDegrees μ) realKind u
      (fun k θ ↦ θ = T.label (orthogonalSmall μ k)))
    (Λ : Fin (m+1) → ℝ) (e : Fin (m+1) ≃ (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (c : ℝ) (he : ∀ i, Λ i = realSpectrum hN hm u (e i) + c)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ θ, TensorNeighbor σ (T.label μ) θ ∧
      ∃ v ∈ θ.isotypic (inCoordinates R Z).coaction, (B.toForm v v).re < 0 := by
  obtain ⟨hu,ht⟩ := (hY.real R Y Z SectionNine.External.complex_spherical T.label hm).lists
    (fun hsym ↦ realLists hN hm hsym)
  let D := (realLists hN hm hu).data
  rw [he,he,add_sub_add_right_eq_sub] at hgap
  have hem (j) : realSpectrum hN hm u j ≤ realSpectrum hN hm u (e i.succ) ∨
      realSpectrum hN hm u (e i.castSucc) ≤ realSpectrum hN hm u j := by
    obtain ⟨b,rfl⟩ := e.surjective j
    rcases le_or_gt b i.castSucc with h | h
    · have h' := hΛ h
      rw [he,he,add_le_add_iff_right] at h'
      exact .inr h'
    · have h' := hΛ (Fin.castSucc_lt_iff_succ_le.mp h)
      rw [he,he,add_le_add_iff_right] at h'
      exact .inl h'
  obtain ⟨G⟩ := exists_gap zero_le_one D.symmetric hgap ⟨_,rfl⟩ ⟨_,rfl⟩ hem
  have hex : ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
    by_contra! hb
    have ho := D.outer G hb
    have hs := (realLists hN hm hu).opposite G.direction ho.compact
    have hzero (j) := zero_single hN hm G.direction hs j (hz.le.trans (Nat.zero_le _))
    obtain ⟨a,b,hab⟩ := ho.proper
    rw [hzero,hzero] at hab
    exact (lt_irrefl _) hab
  obtain ⟨k,j,hj⟩ := hex
  obtain ⟨τ,_,ht',hv⟩ := real_transfer_at R σ (D := (realLists hN hm hu).data)
    T hm B (fun k ↦ decide (k.val = 1)) (angular_order hN hm hu)
    (fun k τ h ↦ (ht k B hB hp τ h).comparison) k j hj
  exact ⟨T.label τ,ht',hv⟩

end ClassicalFPP.ABPTV
