import AlgebraicFPP.Symplectic.ConjugatedCompactPoints
import AlgebraicFPP.Symplectic.QuaternionicCompactPermutation
import AlgebraicFPP.Symplectic.QuaternionicCompactEvaluationHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFrobeniusProductAction

/-! Conjugation on the restriction of a compact type to the quaternionic product. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicLieCentralizerHopfIdeal quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
local notation "Sp[" n "]" => Matrix.symplecticGroup (Fin n) ℂ
local notation "M₀" => ((Fin s → Sp[1]) × Sp[m])
local notation "ι₀" => quaternionicOrdinaryCompactProductHom s m ℂ
local notation "p₀" => quaternionicOrdinaryCompactProductEval s m d

/-- Conjugation by the same permutation in the two compact factors
identifies the restrictions with their simultaneous relabelling. -/
theorem compact_source_permutation (π : Equiv.Perm (Fin s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :
    let c := corestrictRationalComodule (r).toCoalgHom δ.action
    ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ),
      ∀ g v, E (atPoint ((p₀) g) c v) =
        atPoint ((p₀) (lineReordering s m π g)) c (E v) := by
  let p := compactPairEvaluation (s+m) s (compactLinePermutation s m π)
  refine conjugate_corestriction (r) δ.action p (p₀) ((p₀) ∘ lineReordering s m π) ?_
  intro g
  let J := compactPairEvaluation (s+m) s
  have hpoint (u : M₀) : toConv (((p₀) u).comp (r).toAlgHom) = J ((ι₀) u) :=
    (congrArg toConv (quaternionicOrdinaryCompactProductEval_comp_restriction s m u)).trans
      (compactPairEvaluation_apply _ _ ((ι₀) u)).symm
  have hperm := congrArg J (compactLinePermutation_mul s m π g)
  exact (congrArg (fun z ↦ p * z) (hpoint g)).trans <|
    (map_mul J _ _).symm.trans <| hperm.trans <| (map_mul J _ _).trans <|
      congrArg (fun z ↦ z * p) (hpoint (lineReordering s m π g)).symm

end ClassicalFPP.SectionFive
