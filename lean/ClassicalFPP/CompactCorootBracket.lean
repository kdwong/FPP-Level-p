import ClassicalFPP.ProductComplexKilling

noncomputable section
open LieAlgebra LieModule

namespace ClassicalFPP

/-- The canonical coroot of a nonzero root is the bracket of vectors in
the corresponding opposite root spaces. -/
theorem canonicalCoroot_bracket {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (γ : H.root) :
    ∃ (x : rootSpace H (γ.1 : H → ℂ))
      (y : rootSpace H (fun z ↦ -γ.1 z)),
      ⁅(x : L), (y : L)⁆ = (IsKilling.coroot γ.1 : L) := by
  have hn := H.isNonZero_coe_root γ
  obtain ⟨h, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero hn
  exact ⟨⟨e, he⟩, ⟨f, hf⟩,
    ht.lie_e_f.trans (ht.h_eq_coroot hn he hf)⟩

end ClassicalFPP
