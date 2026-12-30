import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourSymplecticTheorem23
import ClassicalFPP.SectionFourLemma44Planes
import ClassicalFPP.SectionFourLemma44Zero
import ClassicalFPP.SectionFourCentralDuality
import ClassicalFPP.ExternalSymplecticClassification

/-! Lemma 4.4 from the established compact results and the authorized
SR--V/Langlands classification inputs. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The full inducing assertion in normal form, including zero planes,
zero residual rank, and every wall of the closed Langlands chamber. -/
theorem centralNormalInductionStatement_of_classification
    {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements) :
    CentralNormalInductionStatement mu hmu hlen hform := by
  by_cases hs0 : s = 0
  · subst s
    exact centralNormalInductionStatement_zero mu hmu hlen hform (hSRV.zero n)
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs0
    have hs : 2 * s ≤ n := by omega
    intro X delta hX hlow hdelta psi hpsi hreal
    rw [dif_pos hpos]
    exact centralPlaneInducingDatum_of_srv s hs hpos mu hmu hlen hform
      h23 (hSRV.real n s j b hs hpos mu hmu hlen hform)
      (hSRV.discrete n s j b hs hpos mu hmu hlen hform)
      X delta hX hlow hdelta psi hpsi hreal

/-- Lemma 4.4. The oriented central weight is chosen once, before the
quantification over prescribed representations. The actual normalized
induction, full compact actions and the same real continuous parameter
are retained. Theorem 2.3 supplies the bottom-layer assertion. The SR--V
classification hypotheses are explicit. -/
theorem original_lemma44
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements) :
    Lemma44Statement := by
  intro n mu hmu
  obtain ⟨⟨s, j, b, hlen, hform⟩, hupper, hlower⟩ := original_lemma44_compact mu hmu
  refine ⟨?_, hupper, hlower⟩
  rcases hform with hform | hform
  · let hcentral := centralWeight_antitone mu hmu
    exact ⟨s, j, b, centralWeight mu, Or.inl rfl, hcentral, hlen, hform,
      centralNormalInductionStatement_of_classification (centralWeight mu) hcentral hlen hform
        (symplecticTheorem23 (centralRank mu)) hSRV⟩
  · let hdual := dualWeight_antitone (centralWeight mu) (centralWeight_antitone mu hmu)
    exact ⟨s, j, b, dualWeight (centralWeight mu), Or.inr rfl, hdual, hlen, hform,
      centralNormalInductionStatement_of_classification (dualWeight (centralWeight mu)) hdual
        hlen hform (symplecticTheorem23 (centralRank mu)) hSRV⟩

end ClassicalFPP.SectionFour
