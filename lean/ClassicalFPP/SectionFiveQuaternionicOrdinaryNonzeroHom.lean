import ClassicalFPP.SectionFiveQuaternionicPrescribedProductHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHomMultiplicity
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners
import ClassicalFPP.SectionFiveQuaternionicZeroRightTrivial

/-! Nonzero rational branching for the original type and actual ordinary inducing coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

section Factor
variable (a n : ℕ)
local notation "ε" => signaturePlaneSign (Fin a) (Fin (n + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair a (n + 1)
local notation "D" => originalQuaternionicCompactWeightData a (n + 1)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

private theorem zeroLeftFactor_positive (ha : 0 < a)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a (n + 1)))
    (lam : Weight (n + 1))
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight a (n + 1) (fun _ ↦ 0) lam)) :
    ∃ η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)),
      OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (lam i : ℂ))) ∧
        ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
          ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a (n + 1)) →ₐ[ℂ] ℂ)
            (v : Fin δ.dim → ℂ),
            E (atPoint k δ.action v) =
              atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra a)
                (quaternionicCompactCoordinateAlgebra (n + 1))).toAlgHom) η.action (E v) := by
  cases a with
  | zero => omega
  | succ p => exact originalQuaternionic_zero_left_factor p n δ lam hδ
end Factor

section Zero
variable (m : ℕ)
local notation "s" => 0
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem ordinaryHom_nonzero_zero
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := c δ
    letI := (Z lam).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 := by
  have hw : originalQuaternionicRowWeight (0 + m) 0 (fun _ ↦ 0) lam = 0 := by
    simp [originalQuaternionicRowWeight, minusculeRowWeight]
  have hδ0 : (originalQuaternionicCompactWeightData (0 + m) 0).IsHighestWeight δ 0 :=
    (congrArg (fun χ ↦ (originalQuaternionicCompactWeightData (0 + m) 0).IsHighestWeight δ χ) hw).mp hδ
  have htriv := originalQuaternionic_zero_right_trivial (0 + m) δ hδ0
  let E := htriv.choose
  have hE := htriv.choose_spec
  letI := c δ
  letI := (Z lam).coaction
  let F : (Fin δ.dim → ℂ) →ₗ[ℂ] (quaternionicResidualOrdinarySymmetricCoefficient 0 m lam).V := by
    change (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ
    exact E.toLinearMap
  have hc : F.rTensor B ∘ₗ (c δ).coact = (Z lam).coaction.coact ∘ₗ F := by
    apply colinear_of_algebraicPoints (quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate 0 m)
    intro p v
    have ht (z : (quaternionicResidualOrdinarySymmetricCoefficient 0 m lam).V) :
        atPoint p (quaternionicResidualOrdinarySymmetricCoefficient 0 m lam).coaction z = z := by
      exact Representations.trivialCoefficients_atPoint _ p _ z
    have hs := SectionFour.pairCoordinate_corestrict_atPoint (r) δ.action p v
    calc
      F (atPoint p (c δ) v) = F (atPoint (p.comp (r).toAlgHom) δ.action v) :=
        congrArg F hs
      _ = F v := hE (p.comp (r).toAlgHom) v
      _ = atPoint p (Z lam).coaction (F v) := (ht (F v)).symm
  refine ⟨⟨F, hc⟩, ?_⟩
  intro hz
  have h := congrArg (fun f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V ↦ f (E.symm 1)) hz
  change E (E.symm 1) = 0 at h
  exact one_ne_zero ((E.apply_symm_apply 1).symm.trans h)
end Zero

section Positive
variable (n m : ℕ)
local notation "s" => n + 1
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem ordinaryProductEval_ambient
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ) :
    (quaternionicOrdinaryCompactProductEval s m d g).comp (r).toAlgHom =
      quaternionicCompactProductComplexEval (s + m) s
        (quaternionicOrdinaryCompactProductHom s m ℂ g).1
        (quaternionicOrdinaryCompactProductHom s m ℂ g).2 := by
  apply AlgHom.ext
  intro a
  rfl

private theorem ordinaryHom_nonzero_succ
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := c δ
    letI := (Z lam).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 := by
  let hfactor := zeroLeftFactor_positive (n + 1 + m) n (by omega) δ lam hδ
  let η := hfactor.choose
  have hη := hfactor.choose_spec.1
  let E := hfactor.choose_spec.2.choose
  have hE := hfactor.choose_spec.2.choose_spec
  let hmap := originalCompactType_prescribedProduct_hom n η lam hη
  let f := hmap.choose
  have hf := hmap.choose_spec.1
  have hfg := hmap.choose_spec.2
  letI := c δ
  letI := (Z lam).coaction
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates (n + 1) m lam
  let F := C.symm.toLinearMap.comp (f.comp E.toLinearMap)
  have hCF (v : Fin δ.dim → ℂ) : C (F v) = f (E v) := C.apply_symm_apply _
  have hF0 : F ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := E.surjective v
    have h := congrArg C (LinearMap.congr_fun hz w)
    simpa only [hCF, map_zero, LinearMap.zero_apply] using h
  have hc : F.rTensor B ∘ₗ (c δ).coact = (Z lam).coaction.coact ∘ₗ F := by
    apply (quaternionicResidualOrdinaryCompact_colinear_iff_product (n + 1) m
      (c δ) (Z lam).coaction F).mpr
    intro g v
    apply C.injective
    let p := quaternionicOrdinaryCompactProductEval (n + 1) m
      (quaternionicResidualRegularParameters (n + 1)) g
    let G := (quaternionicOrdinaryCompactProductHom (n + 1) m ℂ g).2
    let T := PiTensorProduct.map
      (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g.1 i).val) (lam i))
    have hp : (((quaternionicOrdinaryCompactProductEval (n + 1) m
        (quaternionicResidualRegularParameters (n + 1)) g).comp (r).toAlgHom).comp
          (productCoordinateInr (quaternionicCompactCoordinateAlgebra (n + 1 + m))
            (quaternionicCompactCoordinateAlgebra (n + 1))).toAlgHom) =
        quaternionicCompactComplexEval (n + 1)
          (quaternionicOrdinaryCompactProductHom (n + 1) m ℂ g).2 := by
      exact (congrArg
        (fun k ↦ k.comp (productCoordinateInr
          (quaternionicCompactCoordinateAlgebra (n + 1 + m))
          (quaternionicCompactCoordinateAlgebra (n + 1))).toAlgHom)
        (ordinaryProductEval_ambient n m g)).trans
          (quaternionicCompactProductComplexEval_right _ _ _ _)
    have hEv : E (atPoint p (c δ) v) = atPoint (quaternionicCompactComplexEval (n + 1) G)
        η.action (E v) :=
      (congrArg E (SectionFour.pairCoordinate_corestrict_atPoint (r) δ.action p v)).trans
        ((hE (p.comp (r).toAlgHom) v).trans
          (congrArg (fun k ↦ atPoint k η.action (E v)) hp))
    have hτ : f (atPoint (quaternionicCompactComplexEval (n + 1) G) η.action (E v)) =
        T (f (E v)) :=
      (congrArg f (quaternionicCompactSymplecticRepresentation_apply
        (n + 1) η.action G (E v)).symm).trans (hfg g.1 (E v))
    calc
      C (F (atPoint p (c δ) v)) = f (E (atPoint p (c δ) v)) := hCF _
      _ = f (atPoint (quaternionicCompactComplexEval (n + 1) G) η.action (E v)) :=
        congrArg f hEv
      _ = T (f (E v)) := hτ
      _ = T (C (F v)) := congrArg T (hCF v).symm
      _ = C (atPoint p (Z lam).coaction (F v)) :=
        (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
          (n + 1) m g lam (F v)).symm
  refine ⟨⟨F, hc⟩, ?_⟩
  intro hz
  exact hF0 (congrArg Hom.toLinearMap hz)
end Positive

section Ordinary
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Nonzero rational branching of the prescribed original compact type,
including the empty family of quaternionic lines. -/
theorem quaternionicResidualOrdinaryHom_nonzero
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := c δ
    letI := (Z lam).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 := by
  cases s with
  | zero => exact ordinaryHom_nonzero_zero m δ lam hδ
  | succ n => exact ordinaryHom_nonzero_succ n m δ lam hδ
end Ordinary

end ClassicalFPP.SectionFive
