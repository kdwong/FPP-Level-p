import ClassicalFPP.DiagonalLaurentPointRestriction

/-! Restriction to the first coordinates of a split diagonal torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable (s m : ℕ)

/-- Pullback along the inclusion of the first s torus coordinates, with
all remaining coordinates equal to one. -/
def diagonalLaurentFrontRestriction :
    DiagonalLaurentCoordinate (Fin (s + m)) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin s) :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ
    { toFun := fun β i ↦ β (i.castAdd m)
      map_zero' := rfl
      map_add' _ _ := rfl }

theorem diagonalLaurentFrontRestriction_evaluation (z : Fin s → ℂˣ) :
    (SectionFour.diagonalLaurentEvaluation s z).comp
        (diagonalLaurentFrontRestriction s m).toAlgHom =
      SectionFour.diagonalLaurentEvaluation (s + m)
        (fun j ↦ Sum.elim z (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)) := by
  apply AlgHom.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single β c =>
    have hm : diagonalLaurentFrontRestriction s m (AddMonoidAlgebra.single β c) =
        AddMonoidAlgebra.single (fun i ↦ β (i.castAdd m)) c := by
      simp [diagonalLaurentFrontRestriction]
    change (SectionFour.diagonalLaurentEvaluation s z)
      (diagonalLaurentFrontRestriction s m (AddMonoidAlgebra.single β c)) = _
    rw [hm]
    have hs (β : Fin (s + m) → ℤ) :
        (∏ i : Fin s, (((z i) ^ β (i.castAdd m) : ℂˣ) : ℂ)) =
          ∏ j : Fin (s + m),
            (((Sum.elim z (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)) ^ β j : ℂˣ) : ℂ) := by
      rw [Fin.prod_univ_add]
      simp
    have hsingle {r : ℕ} (β : Fin r → ℤ) :
        (AddMonoidAlgebra.single β c : DiagonalLaurentCoordinate (Fin r)) =
          c • diagonalLaurentMonomial β := by
      simp [AddMonoidAlgebra.smul_single]
    simp only [hsingle, map_smul, SectionFour.diagonalLaurentEvaluation_monomial, hs]

end ClassicalFPP
