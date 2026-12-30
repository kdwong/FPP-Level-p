import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberCompactPoints
import ClassicalFPP.SectionFiveQuaternionicOrdinaryUntwistedTensorHom
import ClassicalFPP.SectionFiveExchangeOriginalCompact
import ClassicalFPP.SectionFiveQuaternionicProductDifferential

/-! Differentiation of the detecting tensor and its compact reordering in a chamber. -/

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

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra s))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

local notation "chamberProductModel" => (hprod.choose)

abbrev detectingTensorAction :
    (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) →ₗ[ℂ]
      Module.End ℂ ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
  ((LinearMap.rTensorHom (Fin detectingNegative.dim → ℂ)).comp
    (quaternionicCompactMatrixAction (s + m) detectingPositive.action)).coprod
    ((LinearMap.lTensorHom (Fin detectingPositive.dim → ℂ)).comp
      (quaternionicCompactMatrixAction s detectingNegative.action))

theorem hTensorPositiveAction
    (X : LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    (detectingTensorAction detectingPositive detectingNegative) (X, 0) w =
      TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action X)
        LinearMap.id w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    change quaternionicCompactMatrixAction (s + m) detectingPositive.action X u ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] quaternionicCompactMatrixAction s detectingNegative.action 0 v =
        quaternionicCompactMatrixAction (s + m) detectingPositive.action X u ⊗ₜ[ℂ] v
    rw [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]

theorem hProductTensorTangent
    (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := productRationalTensor detectingPositive.action detectingNegative.action
    TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) w =
      (detectingTensorAction detectingPositive detectingNegative) (quaternionicCompactProductDefiningLieEquiv (s + m) s Z) w := by
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  let L := productCoordinateInl (quaternionicCompactCoordinateAlgebra (s + m))
    (quaternionicCompactCoordinateAlgebra s)
  let R := productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
    (quaternionicCompactCoordinateAlgebra s)
  have hl : (quaternionicCompactDefiningLieEquiv (s + m)).symm
        (quaternionicCompactProductDefiningLieEquiv (s + m) s Z).1 =
      coordinateTangentMap (A := ℂ ⊗[ℝ] R[s + m]) (B := globalCoordinates) L Z := by
    change (quaternionicCompactDefiningLieEquiv (s + m)).symm
      (quaternionicCompactDefiningLieEquiv (s + m) (coordinateTangentMap (A := ℂ ⊗[ℝ] R[s + m]) (B := globalCoordinates) L Z)) = _
    exact (quaternionicCompactDefiningLieEquiv (s + m)).symm_apply_apply _
  have hr : (quaternionicCompactDefiningLieEquiv s).symm
        (quaternionicCompactProductDefiningLieEquiv (s + m) s Z).2 =
      coordinateTangentMap (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) R Z := by
    change (quaternionicCompactDefiningLieEquiv s).symm
      (quaternionicCompactDefiningLieEquiv s (coordinateTangentMap (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) R Z)) = _
    exact (quaternionicCompactDefiningLieEquiv s).symm_apply_apply _
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    have h₁ := congrArg (fun D ↦ lieAction (Fin detectingPositive.dim → ℂ) D u) hl.symm
    have h₂ := congrArg (fun D ↦ lieAction (Fin detectingNegative.dim → ℂ) D v) hr.symm
    exact (SectionFour.productRationalTensor_tangent (A₁ := R[s + m]) (A₂ := R[s])
      detectingPositive.action detectingNegative.action Z u v).trans
      (congrArg₂ (fun x y : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ) ↦ x + y)
        (congrArg (fun x : Fin detectingPositive.dim → ℂ ↦ x ⊗ₜ[ℂ] v) h₁)
        (congrArg (fun y : Fin detectingNegative.dim → ℂ ↦ u ⊗ₜ[ℂ] y) h₂))

theorem hProductModelTangent
    (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := τ.action
    TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z)
        (chamberProductModel w) =
      chamberProductModel
        ((detectingTensorAction detectingPositive detectingNegative) (quaternionicCompactProductDefiningLieEquiv (s + m) s Z) w) :=
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  letI := τ.action
  (differential_natural Z chamberProductModel w).trans
    (congrArg chamberProductModel (hProductTensorTangent detectingPositive detectingNegative Z w))

abbrev untwistedTensorVector :
    ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ] (Fin τ.dim → ℂ) :=
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  letI := τ.action
  (chamberProductModel).toLinearMap.comp (TensorProduct.map LinearMap.id
    (quaternionicCompactSymplecticRepresentation s detectingNegative.action
      (symplecticSignConjugatingElement (Fin s))))

abbrev chamberUntwistedTensorVector (a : QuaternionicOrdinaryChamber s) :
    ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ] (Fin τ.dim → ℂ) :=
  ((pointRepresentation τ.action) ((chamberCompactReordering m) a)).comp (untwistedTensorVector detectingPositive detectingNegative τ hprod)

theorem hPointIntertwiner {B V W : Type} [CommRing B] [Bialgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [c : TauCeti.Comodule ℂ B V]
    [d : TauCeti.Comodule ℂ B W]
    (p : B →ₐ[ℂ] ℂ) (f : TauCeti.Comodule.Hom ℂ B V W) (v : V) :
    atPoint p d (f v) = f (atPoint p c v) :=
  atPoint_natural (B := B) (c := c) (d := d) p f.toLinearMap f.map_coact v

theorem hChamberUntwistedTensorProduct (a : QuaternionicOrdinaryChamber s)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod) a w =
      chamberProductModel
        (TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
            (endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a)))
          ((quaternionicCompactSymplecticRepresentation s detectingNegative.action
            (endQuaternionSymplecticHom s (chamberNegativeElement a))).comp
            (quaternionicCompactSymplecticRepresentation s detectingNegative.action
              (symplecticSignConjugatingElement (Fin s)))) w) := by
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  letI := τ.action
  let P := endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a)
  let N := endQuaternionSymplecticHom s (chamberNegativeElement a)
  let U := quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action P
  let V := quaternionicCompactSymplecticRepresentation s detectingNegative.action N
  let Q := quaternionicCompactSymplecticRepresentation s detectingNegative.action
    (symplecticSignConjugatingElement (Fin s))
  let z := TensorProduct.map (LinearMap.id : Module.End ℂ (Fin detectingPositive.dim → ℂ)) Q w
  have hn := hPointIntertwiner (B := globalCoordinates) ((chamberCompactReordering m) a).ofConv chamberProductModel z
  have ht := quaternionicTensor_at_symplectic_point (s + m) s
    detectingPositive.action detectingNegative.action P N z
  have hm := TensorProduct.map_map U V LinearMap.id Q w
  exact hn.trans (congrArg (chamberProductModel).toLinearMap (ht.trans hm))

abbrev chamberPullbackCompact (m : ℕ) (a : QuaternionicOrdinaryChamber s) :=
  ((symplecticCoordinateLieEquiv ((positiveChamberPermutation m) a)).symm.toLieHom).prodMap
    ((exchangeSignLieEquiv (Fin s)).toLieHom.comp
      (symplecticCoordinateLieEquiv a.1).symm.toLieHom)

theorem hChamberTensorTangent (a : QuaternionicOrdinaryChamber s)
    (D : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := τ.action
    TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D)
        ((chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod) a w) =
      (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod) a ((detectingTensorAction detectingPositive detectingNegative)
        ((chamberPullbackCompact m) a (quaternionicCompactProductDefiningLieEquiv (s + m) s D)) w) := by
  letI := τ.action
  let A := quaternionicCompactProductDefiningLieEquiv (s + m) s D
  let B := (chamberPullbackCompact m) a A
  let G := quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
    (endQuaternionSymplecticHom (s + m) ((chamberPositiveElement m) a))
  let Q := quaternionicCompactSymplecticRepresentation s detectingNegative.action
    (symplecticSignConjugatingElement (Fin s))
  let N₀ := quaternionicCompactSymplecticRepresentation s detectingNegative.action
    (endQuaternionSymplecticHom s (chamberNegativeElement a))
  let N := N₀.comp Q
  let positiveAction := quaternionicCompactMatrixAction (s + m) detectingPositive.action
  let negativeAction := quaternionicCompactMatrixAction s detectingNegative.action
  have hpos (u : Fin detectingPositive.dim → ℂ) : positiveAction A.1 (G u) = G (positiveAction B.1 u) := by
    let Y := (symplecticCoordinateLieEquiv ((positiveChamberPermutation m) a)).symm A.1
    have h := hNativePermutationCovariance detectingPositive.action ((positiveChamberPermutation m) a) Y u
    dsimp only [Y] at h
    rw [LieEquiv.apply_symm_apply] at h
    exact h
  have hneg (v : Fin detectingNegative.dim → ℂ) : negativeAction A.2 (N v) = N (negativeAction B.2 v) := by
    let Y := (symplecticCoordinateLieEquiv a.1).symm A.2
    have h := hNativePermutationCovariance detectingNegative.action a.1 Y (Q v)
    dsimp only [Y] at h
    rw [LieEquiv.apply_symm_apply] at h
    change negativeAction A.2 (N v) = N₀ (negativeAction Y (Q v)) at h
    exact h.trans (congrArg N₀ (hQuarterTurnCompactCovariance detectingNegative.action Y v))
  have hTensor :
      ((detectingTensorAction detectingPositive detectingNegative) A).comp (TensorProduct.map G N) =
        (TensorProduct.map G N).comp ((detectingTensorAction detectingPositive detectingNegative) B) := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    change (positiveAction A.1 (G u) ⊗ₜ[ℂ] N v) + (G u ⊗ₜ[ℂ] negativeAction A.2 (N v)) =
      TensorProduct.map G N ((positiveAction B.1 u ⊗ₜ[ℂ] v) + (u ⊗ₜ[ℂ] negativeAction B.2 v))
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hpos, hneg]
  calc
    _ = chamberProductModel ((detectingTensorAction detectingPositive detectingNegative) A (TensorProduct.map G N w)) := by
      rw [hChamberUntwistedTensorProduct detectingPositive detectingNegative τ hprod, hProductModelTangent detectingPositive detectingNegative τ hprod]
    _ = chamberProductModel (TensorProduct.map G N ((detectingTensorAction detectingPositive detectingNegative) B w)) :=
      congrArg chamberProductModel (LinearMap.congr_fun hTensor w)
    _ = _ := (hChamberUntwistedTensorProduct detectingPositive detectingNegative τ hprod a _).symm

end ClassicalFPP.SectionFive.Chamber
