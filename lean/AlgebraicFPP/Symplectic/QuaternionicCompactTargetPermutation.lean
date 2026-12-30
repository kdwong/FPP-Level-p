import AlgebraicFPP.Symplectic.QuaternionicCompactPermutation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFrobeniusProductAction

/-! Permuting the tensor factors of the symmetric-power coefficient. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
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

open SectionFour Langlands.ClassicalAndExceptionalGroups

local notation "T" => quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m

theorem compact_target_permutation (π : Equiv.Perm (Fin s)) (lam : Fin s → ℕ) :
    ∃ F : (Z lam).V ≃ₗ[ℂ] (Z (lam ∘ π.symm)).V,
      ∀ g v, F (atPoint ((p₀) g) (Z lam).coaction v) =
        atPoint ((p₀) (lineReordering s m π g)) (Z (lam ∘ π.symm)).coaction (F v) := by
  let U := PiTensorProduct.reindex ℂ (fun i : Fin s ↦ Sym[ℂ]^(lam i) (ℂ × ℂ)) π
  let F := (T lam).trans (U.trans (T (lam ∘ π.symm)).symm)
  have hF (v) : T (lam ∘ π.symm) (F v) = U (T lam v) :=
    (T (lam ∘ π.symm)).apply_symm_apply _
  refine ⟨F, fun g v ↦ ?_⟩
  apply (T (lam ∘ π.symm)).injective
  have hsrc := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
    s m g lam v
  have htgt := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
    s m (lineReordering s m π g) (lam ∘ π.symm) (F v)
  have hmap := (PiTensorProduct.map_reindex
    (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g.1 i).val) (lam i))
    π (T lam v)).symm
  let D := PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
    (symplecticLinePairAction ((lineReordering s m π g).1 i).val) ((lam ∘ π.symm) i))
  exact (hF _).trans <| (congrArg U hsrc).trans <| hmap.trans <|
    (congrArg D (hF v).symm).trans htgt.symm

end ClassicalFPP.SectionFive
