import ClassicalFPP.SectionFiveQuaternionicOrdinarySharedDiagonal
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactIrreducible
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHighestSpace

/-! The inducing highest character occurs in every nonzero original compact quotient. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- A nonzero map from any original compact type to the actual inducing
coefficient gives a nonzero vector of the inducing highest torus character,
in every rank. The vector lies in the original compact type itself. -/
theorem quaternionicResidualOrdinaryHom_lift_highest_character
    (δ : CompactType A₀) (lam : Weight s) :
    letI := c δ
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
        ∀ z : Fin s → ℂˣ,
          atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp
            (r).toAlgHom) δ.action v = (∏ i, (z i : ℂ) ^ lam i) • v := by
  letI := c δ
  letI := (Z lam).coaction
  intro f hf
  let t := corestrictRationalComodule (φ).toCoalgHom δ.action
  let p := fun z : Fin s → ℂˣ ↦ quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)
  let e := fun z ↦ atPoint (p z) (Z lam).coaction
  let χ := fun z : Fin s → ℂˣ ↦ ∏ i, (z i : ℂ) ^ lam i
  have ht (z : Fin s → ℂˣ) (v : Fin δ.dim → ℂ) :
      atPoint (SectionFour.diagonalLaurentEvaluation s z) t v =
        atPoint ((p z).comp (r).toAlgHom) δ.action v :=
    (SectionFour.pairCoordinate_corestrict_atPoint (φ) δ.action
      (SectionFour.diagonalLaurentEvaluation s z) v).trans
        (congrArg (fun q ↦ atPoint q δ.action v)
          (quaternionicResidualOrdinarySharedDiagonalCoordinate_point s m z))
  have hcomm (z : Fin s → ℂˣ) (v : Fin δ.dim → ℂ) :
      f.toLinearMap (atPoint (SectionFour.diagonalLaurentEvaluation s z) t v) =
        e z (f.toLinearMap v) :=
    (congrArg f (ht z v)).trans
      ((congrArg f (SectionFour.pairCoordinate_corestrict_atPoint (r) δ.action (p z) v).symm).trans
        (atPoint_natural (p z) f.toLinearMap f.map_coact v).symm)
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let y := C.symm (quaternionicResidualCoefficientHighest lam)
  have hy : y ≠ 0 := by
    intro hz
    apply quaternionicResidualCoefficientHighest_ne_zero lam
    exact (C.apply_symm_apply _).symm.trans ((congrArg C hz).trans (map_zero C))
  have hyχ : ∀ z, e z y = χ z • y := fun z ↦
    quaternionicResidualOrdinaryHighest_diagonal s m lam z (fun _ ↦ 1)
  have hsurj := quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam (c δ) f hf
  have himage : y ∈ f.toLinearMap.range := hsurj y
  have hlift := diagonalLaurent_lift_character s t e f.toLinearMap hcomm χ y hyχ himage
  let v := hlift.choose
  have hv := hlift.choose_spec
  refine ⟨v, ?_, fun z ↦ (ht z v).symm.trans (hv.2 z)⟩
  intro hz
  exact hy (hv.1.symm.trans ((congrArg f.toLinearMap hz).trans (map_zero f.toLinearMap)))

end ClassicalFPP.SectionFive
