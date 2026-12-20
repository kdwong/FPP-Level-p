import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourCentralZeroFineClassification

/-! The complete inducing assertion of Lemma 4.4 when there are no
discrete planes, for the same prescribed representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The complete statement, including the actual quotient and the
dominant real continuous parameter, follows from the authorized SR--V
realization when s = 0. Rank zero and chamber walls are included. -/
theorem centralNormalInductionStatement_zero
    {n j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * 0 + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < 0 + j then 1 else if i.val < 0 + j + b then 0 else -1)
    (hSRV : (originalZeroFinePrincipalData n).Proposition41LanglandsStatement) :
    CentralNormalInductionStatement mu hmu hlen hform := by
  intro V _ _ Y delta hY hlow hdelta psi hpsi hreal
  have hline (i : Fin n) : mu i = if i.val < j then 1 else 0 := by
    have hi : i.val < j + b := by omega
    simpa only [Nat.zero_add, if_pos hi] using hform i
  obtain ⟨S, nu, hdom, hnureal, _, hquotient⟩ :=
    centralZero_exists_prescribed_sign_quotient (by omega) hSRV
      Y mu hmu hline delta hY hlow hdelta psi hpsi hreal
  simpa only [Nat.lt_irrefl, dite_false, centralSubsetSignModule] using
    (show ∃ (S : Set.powersetCard (Fin n) j) (nu : Module.Dual ℂ (Fin n → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant nu ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate nu i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toPairModule
        ((originalZeroFinePrincipalData n).principal (centralSubsetSignModule S.val) nu)
      from ⟨S, nu, hdom, hnureal, hquotient⟩)

end ClassicalFPP.SectionFour
