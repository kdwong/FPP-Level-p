import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import AlgebraicFPP.Symplectic.ChamberTensorCoordinates
import AlgebraicFPP.Symplectic.ChamberCompactPoints
import AlgebraicFPP.Symplectic.ChamberLowestCoordinates
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters

/-! Evaluation on the reordered inducing fibre, and the tensor product action. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

abbrev compactChamberFrobeniusMap («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a : QuaternionicOrdinaryChamber s) :
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V →
      (Fin «η».dim → ℂ) →ₗ[ℂ] (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
  letI := «η».action
  letI := (chamberFamily t.val a).coaction
  fun f ↦ (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a).comp
    (f.toLinearMap.comp ((pointRepresentation «η».action) ((chamberCompactReordering m) a)))

variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)

include hChamberEvaluationInjective in
theorem hCompactChamberFrobeniusNonzero («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a : QuaternionicOrdinaryChamber s) :
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V,
      f ≠ 0 → (compactChamberFrobeniusMap F t) «η» a f ≠ 0 := by
  letI := «η».action
  letI := (chamberFamily t.val a).coaction
  intro f hf hzero
  refine hf (hChamberEvaluationInjective t a «η».action f 0 (fun z ↦ ?_))
  let ρ := pointRepresentation «η».action
  let g := (chamberCompactReordering m) a
  let ev := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
  have hround : ρ g (ρ g⁻¹ z) = z :=
    LinearMap.congr_fun ((ρ.map_mul g g⁻¹).symm.trans
      ((congrArg ρ (mul_inv_cancel g)).trans ρ.map_one)) z
  have he := LinearMap.congr_fun hzero (ρ g⁻¹ z)
  exact (congrArg (fun w ↦ ev (f w)) hround.symm).trans (he.trans (map_zero ev).symm)

theorem hCompactChamberFrobeniusProduct («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a : QuaternionicOrdinaryChamber s) :
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V)
      (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
      (v : Fin «η».dim → ℂ),
      (compactChamberFrobeniusMap F t) «η» a f ((pointRepresentation «η».action) ((inducingCompactPoint s m) q) v) =
        PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q.1 j).val) (lam j)) ((compactChamberFrobeniusMap F t) «η» a f v) := by
  letI := «η».action
  letI := (chamberFamily t.val a).coaction
  intro f q v
  let degrees := quaternionicChamberDegrees a lam
  let N := quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
  let χ := quaternionicResidualOrdinaryStandardParameters s m degrees
    (quaternionicChamberExponents a (F.exponentsAt t.val))
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
  let ev := N.parameterEvaluation (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ Z
  let C := quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees
  let E := (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
  let q' := (fun j ↦ q.1 (a.1.symm j), q.2)
  let w := (pointRepresentation «η».action) ((chamberCompactReordering m) a) v
  have hsource : (pointRepresentation «η».action) ((chamberCompactReordering m) a)
        ((pointRepresentation «η».action) ((inducingCompactPoint s m) q) v) =
      (pointRepresentation «η».action) ((inducingCompactPoint s m) q') w := by
    change _ = (pointRepresentation «η».action) ((inducingCompactPoint s m) q')
      ((pointRepresentation «η».action) ((chamberCompactReordering m) a) v)
    rw [← Module.End.mul_apply, ← map_mul, hChamberCompactReorderingProduct,
      map_mul, Module.End.mul_apply]
  have hnatural := (atPoint_natural (B := globalCoordinates)
    (V := Fin «η».dim → ℂ) (W := (chamberFamily t.val a).V)
    (c := «η».action) (d := (chamberFamily t.val a).coaction)
    ((inducingCompactPoint s m) q').ofConv f.toLinearMap f.map_coact w).symm
  have hpoint : ((inducingCompactPoint s m) q').ofConv =
      (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q').comp
        N.parabolicData.compact.coordinate.toAlgHom := by
    simpa only [N, quaternionicResidualOrdinaryNormalizedData_compact_coordinate] using
      hInducingCompactPoint q'
  have heval := N.parameterEvaluation_atPoint
    (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ Z
    (quaternionicResidualOrdinaryStandardParameters_value s m degrees
      (quaternionicChamberExponents a (F.exponentsAt t.val)))
    (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q') (f w)
  have hp := congrArg (fun p ↦ atPoint p (chamberFamily t.val a).coaction (f w)) hpoint
  have hw := (congrArg f.toLinearMap hsource).trans (hnatural.trans hp)
  have hf := (congrArg ev hw).trans heval.symm
  have hc := (congrArg C hf).trans (hFullCoefficientProduct degrees q' (ev (f w)))
  exact (congrArg E hc).trans (hTensorProductReindex a q.1 (C (ev (f w))))


variable {δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)}
    {lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra s)}
    {lowestNegativeCoordinates : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin lowestNegativeType.dim → ℂ)}
    (hLowestNegativeCoordinates : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (u : Fin δ.dim → ℂ), lowestNegativeCoordinates (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) lowestNegativeType.action
            (lowestNegativeCoordinates u))

include hLowestNegativeCoordinates in
theorem hLowestChamberFrobeniusNegativeProduct
    (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin δ.dim → ℂ),
      (compactChamberFrobeniusMap F t) δ a f
          ((pointRepresentation δ.action) ((complexMatrixPoint s m)
            (1, symplecticSignConjugation (Fin s) ℂ (symplecticLineProduct (Fin s) ℂ q))) v) =
        PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q j).val) (lam j))
            ((compactChamberFrobeniusMap F t) δ a f v) := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro f q v
  let g := quaternionicOrdinaryCompactProductHom s m ℂ (q, 1)
  have hpoint : (complexMatrixPoint s m) g =
      (complexMatrixPoint s m) (g.1, 1) * (complexMatrixPoint s m) (1, g.2) := by
    rw [← map_mul]
    apply congrArg (complexMatrixPoint s m)
    exact Prod.ext (by simp) (by simp)
  have hsource : (pointRepresentation δ.action) ((inducingCompactPoint s m) (q, 1)) v =
      (pointRepresentation δ.action) ((complexMatrixPoint s m)
        (1, symplecticSignConjugation (Fin s) ℂ (symplecticLineProduct (Fin s) ℂ q))) v := by
    change (pointRepresentation δ.action) ((complexMatrixPoint s m) g) v = _
    rw [hpoint, map_mul, Module.End.mul_apply, hLowestPositiveCompactFixed (s := s) (m := m) hLowestNegativeCoordinates]
    change (pointRepresentation δ.action)
        ((complexMatrixPoint s m) (1, (quaternionicOrdinaryCompactProductHom s m ℂ (q, 1)).2)) v = _
    rw [quaternionicOrdinaryCompactProductHom_right]
  have h := hCompactChamberFrobeniusProduct F t δ a f (q, 1) v
  rw [hsource] at h
  exact h

end ClassicalFPP.SectionFive.Chamber
