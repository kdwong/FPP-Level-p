import ClassicalFPP.SectionTenParameter

/-! Uniqueness of the parabolic data attached to a fixed grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option autoImplicit false
namespace ClassicalFPP.SectionTen.ParabolicData

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- A retraction onto the Levi is unique once its kernel is prescribed. -/
theorem unique (D D' : ParabolicData g) (hC : D.C = D'.C)
    (hz : (D.grading : g) = (D'.grading : g)) (hq : D.q = D'.q) (hl : D.l = D'.l)
    (hd : D.degree = D'.degree) (u : LieSubalgebra ℂ g)
    (hu : ∀ y, D.π y = 0 ↔ y.val ∈ u) (hu' : ∀ y, D'.π y = 0 ↔ y.val ∈ u) : D = D' := by
  cases D with
  | mk C z q l hc le p hp n =>
    cases D' with
    | mk C' z' q' l' hc' le' p' hp' n' =>
      dsimp only at hC hz hq hl hd hu hu'
      subst C' q' l' n'
      have h : z = z' := Subtype.ext hz
      subst z'
      have e : p = p' := by
        apply LieHom.ext
        intro y
        have hy : (y - LieSubalgebra.inclusion le (p y) : q).val ∈ u := by
          apply (hu _).mp
          rw [map_sub,hp,sub_self]
        have he := (hu' (y - LieSubalgebra.inclusion le (p y))).mpr hy
        rw [map_sub,hp',sub_eq_zero] at he
        exact he.symm
      subst p'
      rfl

end ClassicalFPP.SectionTen.ParabolicData
