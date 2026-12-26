import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactPointSeparation

/-! Rational equivariance for the ACTUAL compact centralizer is equivalent to equivariance on the prescribed product. -/

noncomputable section
open Matrix ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- Every complex point of the ACTUAL compact inducing group is one of the prescribed product points. -/
theorem quaternionicResidualOrdinaryCompactProductEval_surjective :
    Function.Surjective (quaternionicOrdinaryCompactProductEval s m d) := by
  intro p
  obtain ⟨g, hg⟩ := quaternionicResidualOrdinaryCompactPoint_exhaustion s m ℂ p
  refine ⟨g, ?_⟩
  have hc : (quaternionicOrdinaryCompactProductEval s m d g).comp (r).toAlgHom = p.comp (r).toAlgHom := by
    apply quaternionicCompactProductCoordinate_ext (s + m) s
    rw [quaternionicOrdinaryCompactProductEval_matrix, hg, quaternionicOrdinaryCompactProductComplexEval_matrix]
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := quaternionicLieCentralizerRestriction_surjective (s + m) s H b
  exact AlgHom.congr_fun hc a

/-- The product-point criterion proves full rational equivariance, with
point separation supplied by the proved actual coordinate comparison. -/
theorem quaternionicResidualOrdinaryCompact_colinear_iff_product
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (e : TauCeti.Comodule ℂ B W) (f : V →ₗ[ℂ] W) :
    (f.rTensor B).comp c.coact = e.coact.comp f ↔
      ∀ (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) (v : V),
        f (atPoint (quaternionicOrdinaryCompactProductEval s m d g) c v) =
          atPoint (quaternionicOrdinaryCompactProductEval s m d g) e (f v) := by
  constructor
  · intro hf g v
    exact (atPoint_natural _ f hf v).symm
  · intro hf
    apply colinear_of_algebraicPoints (quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate s m)
    intro p v
    obtain ⟨g, rfl⟩ := quaternionicResidualOrdinaryCompactProductEval_surjective s m p
    exact hf g v

end ClassicalFPP.SectionFive
