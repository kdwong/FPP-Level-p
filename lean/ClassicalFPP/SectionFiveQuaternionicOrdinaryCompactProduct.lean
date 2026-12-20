import ClassicalFPP.SymplecticLineProduct
import ClassicalFPP.SymplecticSignConjugation
import ClassicalFPP.SymplecticProductEmbedding
import ClassicalFPP.SymplecticReindex

/-! The prescribed symplectic factors of the ordinary quaternionic compact subgroup. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (R : Type*) [CommRing R]

/-- The positive compact factor is the direct sum of the independent
symplectic lines and the original residual symplectic space. -/
def quaternionicOrdinaryCompactPositiveHom :
    ((Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) →*
      Matrix.symplecticGroup (Fin (s + m)) R :=
  (symplecticReindex finSumFinEquiv).toMonoidHom.comp
    (symplecticDirectSum.comp
      ((symplecticLineProduct (Fin s) R).prodMap (MonoidHom.id _)))

/-- The prescribed product inside the complexified original compact
group. The negative factor includes the specified sign conjugation. -/
def quaternionicOrdinaryCompactProductHom :
    ((Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) →*
      (Matrix.symplecticGroup (Fin (s + m)) R × Matrix.symplecticGroup (Fin s) R) :=
  (quaternionicOrdinaryCompactPositiveHom s m R).prod
    (((symplecticSignConjugation (Fin s) R).toMonoidHom.comp
      (symplecticLineProduct (Fin s) R)).comp (MonoidHom.fst _ _))

theorem quaternionicOrdinaryCompactProductHom_left
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicOrdinaryCompactProductHom s m R g).1 =
      symplecticReindex finSumFinEquiv
        (symplecticDirectSum (symplecticLineProduct (Fin s) R g.1, g.2)) := rfl

theorem quaternionicOrdinaryCompactProductHom_right
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicOrdinaryCompactProductHom s m R g).2 =
      symplecticSignConjugation (Fin s) R (symplecticLineProduct (Fin s) R g.1) := rfl

/-- The full prescribed product map is faithful in every rank. -/
theorem quaternionicOrdinaryCompactProductHom_injective :
    Function.Injective (quaternionicOrdinaryCompactProductHom s m R) := by
  intro g h he
  have hp := congrArg Prod.fst he
  have hd := (symplecticReindex (S := R) finSumFinEquiv).injective hp
  have hb := symplecticDirectSum_injective hd
  apply Prod.ext
  · exact symplecticLineProduct_injective (Fin s) R (congrArg Prod.fst hb)
  · exact congrArg
      (fun z : Matrix.symplecticGroup (Fin s) R × Matrix.symplecticGroup (Fin m) R ↦ z.2) hb

/-- The matrix in the negative factor is exactly conjugation by the
fixed sign matrix, rather than an unspecified conjugate subgroup. -/
theorem quaternionicOrdinaryCompactProductHom_negative_matrix
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicOrdinaryCompactProductHom s m R g).2.val =
      symplecticSignMatrix (Fin s) R * (symplecticLineProduct (Fin s) R g.1).val *
        symplecticSignMatrix (Fin s) R := rfl

end ClassicalFPP.SectionFive
