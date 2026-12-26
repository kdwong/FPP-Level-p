import ClassicalFPP.SectionFiveQuaternionicOrdinaryTorusFactors
import ClassicalFPP.SectionFiveQuaternionicCompactHighestSpace

/-! The source character space for the actual ordinary inducing torus. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "f" => (fun (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) ↦
  (quaternionicResidualOrdinaryDiagonalPoint s m z w).comp
    (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom)

/-- The source character space for all actual line and residual Cartan points. -/
def quaternionicResidualOrdinarySourceWeightSpace
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) (β : Fin s → ℤ) :
    Submodule ℂ (Fin δ.dim → ℂ) :=
  ⨅ z : Fin s → ℂˣ, ⨅ w : Fin m → ℂˣ,
    Module.End.eigenspace (atPoint (f z w) δ.action) (∏ i, (((z i) ^ β i : ℂˣ) : ℂ))

/-- Removing the trivial positive factor identifies the ACTUAL source character space
with the original negative compact factor's Cartan character space. -/
theorem quaternionicResidualOrdinarySourceWeightSpace_mem_iff
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ))
    (hE : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (x : Fin δ.dim → ℂ), E (atPoint k δ.action x) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (E x))
    (β : Fin s → ℤ) (x : Fin δ.dim → ℂ) :
    x ∈ quaternionicResidualOrdinarySourceWeightSpace s m δ β ↔
      E x ∈ quaternionicCompactDiagonalWeightSpace s (V := Fin η.dim → ℂ) η.action β := by
  have ha (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
      E (atPoint (f z w) δ.action x) = atPoint (quaternionicCompactDiagonalPoint s z) η.action (E x) := by
    exact (hE (f z w) x).trans (congrArg
      (fun p ↦ atPoint p η.action (E x)) (quaternionicResidualOrdinaryDiagonalPoint_right s m z w))
  constructor
  · intro hx
    apply (Submodule.mem_iInf _).mpr
    intro z
    apply Module.End.mem_eigenspace_iff.mpr
    have hz := Module.End.mem_eigenspace_iff.mp
      (((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx z)) (fun _ ↦ 1))
    exact (ha z (fun _ ↦ 1)).symm.trans ((congrArg E hz).trans (E.map_smul _ x))
  · intro hx
    apply (Submodule.mem_iInf _).mpr
    intro z
    apply (Submodule.mem_iInf _).mpr
    intro w
    apply Module.End.mem_eigenspace_iff.mpr
    apply E.injective
    have hz := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx z)
    exact (ha z w).trans (hz.trans (E.map_smul _ x).symm)

/-- In particular, this identification preserves the character-space dimension. -/
theorem quaternionicResidualOrdinarySourceWeightSpace_finrank
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ))
    (hE : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (x : Fin δ.dim → ℂ), E (atPoint k δ.action x) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (E x)) (β : Fin s → ℤ) :
    Module.finrank ℂ (quaternionicResidualOrdinarySourceWeightSpace s m δ β) =
      Module.finrank ℂ (quaternionicCompactDiagonalWeightSpace s (V := Fin η.dim → ℂ) η.action β) := by
  have heq : quaternionicResidualOrdinarySourceWeightSpace s m δ β =
      (quaternionicCompactDiagonalWeightSpace s (V := Fin η.dim → ℂ) η.action β).comap E.toLinearMap := by
    ext x
    exact quaternionicResidualOrdinarySourceWeightSpace_mem_iff s m δ η E hE β x
  rw [heq, Submodule.comap_equiv_eq_map_symm]
  exact E.symm.finrank_map_eq _

end ClassicalFPP.SectionFive
