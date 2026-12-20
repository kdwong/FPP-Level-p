import ClassicalFPP.CompactTransition

noncomputable section

namespace ClassicalFPP.SectionThree

/-- Lemma 3.7 after the two projected actions of Lemma 3.6 are substituted
in the normalized intertwining identity. -/
theorem transition_of_projected_actions
    {E F V W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W)
    (φ : E →ₗ[ℂ] F) (hφ : Function.Surjective φ)
    (Dplus : E →ₗ[ℂ] V) (Dminus : E →ₗ[ℂ] W) (u κ : ℂ)
    (hplus : Dplus = (u + κ) • i.comp φ)
    (hminus : Dminus = (u - κ) • j.comp φ)
    (hinter : A.comp Dplus = Dminus) (hregular : u + κ ≠ 0) :
    A.comp i = ((u - κ) / (u + κ)) • j := by
  apply compact_transition_of_intertwining A i j φ hφ u κ hregular
  simpa only [hplus, hminus] using hinter

end ClassicalFPP.SectionThree
