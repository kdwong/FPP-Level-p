import ClassicalFPP.CompactBottomLayerHermitianCoefficient
import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.DeterminantDifferential

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u v
variable {B U V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

theorem twist_atPoint {W : Type v} [AddCommGroup W] [Module ℂ W]
    (c : GroupLike ℂ B) (d : TauCeti.Comodule ℂ B W)
    (p : B →ₐ[ℂ] ℂ) (v : W) :
    atPoint p (letI := d; twist (V := W) c) v = p (c : B) • atPoint p d v := by
  change LinearMap.tensorComponent p.toLinearMap (shift W (c : B) (d.coact v)) =
    p (c : B) • LinearMap.tensorComponent p.toLinearMap (d.coact v)
  induction d.coact v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

private theorem lineTrivialization_twist_colinear (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (φ : U ≃ₗ[ℂ] ℂ) (χ : GroupLike ℂ B)
    (hc : ∀ (p : B →ₐ[ℂ] ℂ) u, atPoint p c u = p (χ : B) • u) :
    letI := d
    (lineTensorTrivialization (W := V) φ).toLinearMap.rTensor B ∘ₗ
        (tensorCoactionWith c d).coact =
      (twist (V := V) χ).coact ∘ₗ (lineTensorTrivialization (W := V) φ).toLinearMap := by
  letI := d
  apply colinear_of_algebraicPoints hB
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v =>
    rw [show atPoint p (tensorCoactionWith c d) (u ⊗ₜ[ℂ] v) =
        atPoint p c u ⊗ₜ[ℂ] atPoint p d v from atPoint_tensor p c d u v,
      hc, twist_atPoint]
    change φ (p (χ : B) • u) • atPoint p d v =
      p (χ : B) • atPoint p d (φ u • v)
    simp only [map_smul, smul_smul, smul_eq_mul]

private theorem colinear_comp {W : Type u} [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) (a : TauCeti.Comodule ℂ B W)
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (hf : f.rTensor B ∘ₗ c.coact = d.coact ∘ₗ f)
    (hg : g.rTensor B ∘ₗ d.coact = a.coact ∘ₗ g) :
    (g.comp f).rTensor B ∘ₗ c.coact = a.coact ∘ₗ g.comp f := by
  rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg,
    LinearMap.comp_assoc]

private theorem map_leviIsotypic_le (τ : LeviCompactType B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (f : letI := c; letI := d; Hom ℂ B U V) :
    (τ.isotypic c).map f.toLinearMap ≤ τ.isotypic d := by
  letI := τ.action
  letI := c
  letI := d
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact (le_iSup (fun h : Hom ℂ B (Fin τ.dim → ℂ) V ↦ LinearMap.range h.toLinearMap)
    (f.comp g)) ⟨v, rfl⟩

/-- A rational linear equivalence carries the full original Levi-isotypic subspace
onto the full target isotypic subspace, at arbitrary multiplicity. -/
theorem linearEquiv_map_leviIsotypic (hB : AlgebraicPointsSeparate B)
    (τ : LeviCompactType B) (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (e : U ≃ₗ[ℂ] V) (he : e.toLinearMap.rTensor B ∘ₗ c.coact = d.coact ∘ₗ e.toLinearMap) :
    (τ.isotypic c).map e.toLinearMap = τ.isotypic d := by
  letI := c
  letI := d
  let f : Hom ℂ B U V := ⟨e.toLinearMap, he⟩
  have hi : e.symm.toLinearMap.rTensor B ∘ₗ d.coact = c.coact ∘ₗ e.symm.toLinearMap := by
    apply colinear_of_algebraicPoints hB
    intro p v
    have h := atPoint_natural p e.toLinearMap he (e.symm v)
    change atPoint p d (e (e.symm v)) = e (atPoint p c (e.symm v)) at h
    rw [e.apply_symm_apply] at h
    change e.symm (atPoint p d v) = _
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  let g : Hom ℂ B V U := ⟨e.symm.toLinearMap, hi⟩
  apply le_antisymm (map_leviIsotypic_le τ c d f)
  intro v hv
  have hx : e.symm v ∈ τ.isotypic c :=
    map_leviIsotypic_le τ d c g ⟨v, hv, rfl⟩
  exact ⟨e.symm v, hx, e.apply_symm_apply v⟩

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => Q.compactOppositeNilradical
local notation "W" => Q.noncompactRadicalSubspace
local notation "cW" => Q.noncompactRadicalCoaction hC hB

/-- The ACTUAL character of the determinant of the original noncompact radical. -/
def noncompactDeterminantCharacter : GroupLike ℂ B := by
  letI := cW
  exact ⟨_, isGroupLikeElem_det_coefficientMatrix (C := B) (Module.finBasis ℂ (W))⟩

theorem noncompactDeterminantCharacter_atPoint (p : B →ₐ[ℂ] ℂ) :
    p (Q.noncompactDeterminantCharacter hC hB : B) = (atPoint p (cW)).det := by
  letI := cW
  rw [det_atPoint]
  rfl

/-- The differential of the ACTUAL noncompact determinant character is the
trace of the original differentiated noncompact radical action. -/
theorem noncompactDeterminantCharacter_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D (Q.noncompactDeterminantCharacter hC hB : B) =
      letI := cW
      LinearMap.trace ℂ (W) (lieAction (B := B) (W) D) := by
  letI := cW
  exact tangent_det_coefficientMatrix (Module.finBasis ℂ (W)) D

/-- On the prescribed compact Cartan, that differential is EXACTLY the shift
already used in the statement of External Theorem 2.3. -/
theorem noncompactDeterminantCharacter_shift {D : CompactWeightData P}
    (C : BottomLayerCartan D Q) (T : D.h) :
    tangentFunctional B (C.tangent T)
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints : B) = C.noncompactShift T :=
  Q.noncompactDeterminantCharacter_tangent C.ambientPoints C.leviPoints (C.tangent T)

/-- The actual determinant twist adds EXACTLY the prescribed noncompact shift to
every simultaneous compact-Cartan weight vector. -/
theorem noncompactDeterminantTwist_cartanWeight {D : CompactWeightData P}
    (C : BottomLayerCartan D Q) (τ : LeviCompactType B) (ξ : C.Weight) (v : Fin τ.dim → ℂ)
    (hv : letI := τ.action
      ∀ T, lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent T) v = ξ T • v) :
    letI := (characterTwistLeviType
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ).action
    ∀ T, lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent T) v =
      (ξ + C.noncompactShift) T • v := by
  letI := τ.action
  intro T
  have h := differential_twist (V := Fin τ.dim → ℂ)
    (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) (C.tangent T) v
  rw [Q.noncompactDeterminantCharacter_shift C T] at h
  exact h.trans (by
    change lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent T) v + C.noncompactShift T • v = _
    rw [hv T, LinearMap.add_apply, add_smul])

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "χ" => Q.noncompactDeterminantCharacter hC hB

local instance determinantIsotypicCoefficientGroup : AddCommGroup (U) := TensorProduct.addCommGroup
local instance determinantIsotypicLineTensorGroup :
    AddCommGroup (DeterminantLine (W) ⊗[ℂ] Z.V) := TensorProduct.addCommGroup

/-- The original normalized coefficient, untwisted linearly to the ORIGINAL inducing
space with its ACTUAL noncompact determinant character retained in the coaction. -/
def compactBottomLayerCoefficientUntwist (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) :
    (U) ≃ₗ[ℂ] Z.V :=
  (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z).trans
    (lineTensorTrivialization («W» := Z.V)
      ((Q.compactBottomLayerDeterminantLineEquiv hC hB).symm.trans φ))

set_option backward.isDefEq.respectTransparency.types false in
/-- The preceding original linear equivalence is rational onto the actual character
twist of the original inducing coaction. -/
theorem compactBottomLayerCoefficientUntwist_colinear
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) :
    letI := Z.coaction
    (Q.compactBottomLayerCoefficientUntwist hC hB Z φ).toLinearMap.rTensor B ∘ₗ (cU).coact =
      (twist (V := Z.V) (χ)).coact ∘ₗ
        (Q.compactBottomLayerCoefficientUntwist hC hB Z φ).toLinearMap := by
  letI := Z.coaction
  let e := Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z
  let l := lineTensorTrivialization («W» := Z.V)
    ((Q.compactBottomLayerDeterminantLineEquiv hC hB).symm.trans φ)
  let d := Q.noncompactDeterminantCoefficientCoaction hC hB Z
  have hl : l.toLinearMap.rTensor B ∘ₗ d.coact =
      (twist (V := Z.V) (χ)).coact ∘ₗ l.toLinearMap :=
    lineTrivialization_twist_colinear hB (determinantLineCoaction (cW)) Z.coaction _ (χ)
      (fun p x ↦ (determinantLine_atPoint (cW) p x).trans
        (congrArg (fun z : ℂ ↦ z • x) (Q.noncompactDeterminantCharacter_atPoint hC hB p).symm))
  have hn : e.toLinearMap.rTensor B ∘ₗ (cU).coact = d.coact ∘ₗ e.toLinearMap :=
    Q.compactBottomLayerNormalizedCoefficientEquiv_colinear hC hB Z
  change (l.toLinearMap.comp e.toLinearMap).rTensor B ∘ₗ (cU).coact =
    (twist (V := Z.V) (χ)).coact ∘ₗ (l.toLinearMap.comp e.toLinearMap)
  exact colinear_comp (cU) d (twist (V := Z.V) (χ)) e.toLinearMap l.toLinearMap hn hl

/-- The full type after the ACTUAL determinant twist maps to the original inducing
isotypic component, including all multiplicities. -/
theorem compactBottomLayerCoefficientUntwist_isotypic
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (τ : LeviCompactType B) :
    Submodule.map (Q.compactBottomLayerCoefficientUntwist hC hB Z φ).toLinearMap
        ((characterTwistLeviType (χ) τ).isotypic (cU)) =
      τ.isotypic Z.coaction := by
  letI := Z.coaction
  exact (linearEquiv_map_leviIsotypic hB (characterTwistLeviType (χ) τ) (cU)
    (twist (V := Z.V) (χ)) (Q.compactBottomLayerCoefficientUntwist hC hB Z φ)
    (Q.compactBottomLayerCoefficientUntwist_colinear hC hB Z φ)).trans
      (characterTwistLeviType_isotypic (χ) τ Z.coaction)

/-- One original coefficient untwisting, chosen before the type, restricts to an
equivalence from each original inducing isotypic space onto its ACTUAL twisted
coefficient isotypic space. -/
def compactBottomLayerInducingIsotypicEquiv
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (τ : LeviCompactType B) :
    τ.isotypic Z.coaction ≃ₗ[ℂ] (characterTwistLeviType (χ) τ).isotypic (cU) :=
  ((Q.compactBottomLayerCoefficientUntwist hC hB Z φ).ofSubmodules _ _
    (Q.compactBottomLayerCoefficientUntwist_isotypic hC hB Z φ τ)).symm

theorem compactBottomLayerInducingIsotypicEquiv_untwist
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (τ : LeviCompactType B) (v : τ.isotypic Z.coaction) :
    Q.compactBottomLayerCoefficientUntwist hC hB Z φ
        (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ v : U) = (v : Z.V) := by
  change Q.compactBottomLayerCoefficientUntwist hC hB Z φ
    ((Q.compactBottomLayerCoefficientUntwist hC hB Z φ).symm (v : Z.V)) = (v : Z.V)
  exact (Q.compactBottomLayerCoefficientUntwist hC hB Z φ).apply_symm_apply v

/-- The original coefficient untwisting preserves the full original inducing
Hermitian form exactly; the inducing form may be indefinite or degenerate. -/
theorem compactBottomLayerCoefficientUntwist_form
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (hreal : P.AdjointDefinedOverReal)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal)) (x y : U) :
    bZ.toForm (Q.compactBottomLayerCoefficientUntwist hC hB Z φ x)
        (Q.compactBottomLayerCoefficientUntwist hC hB Z φ y) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ x y := by
  exact Q.compactBottomLayerNormalizedCoefficient_isometry hC hB hreal Z φ bZ x y

/-- The canonical full isotypic equivalences preserve the ORIGINAL inducing
Hermitian form with the SAME normalization one for EVERY Levi type. -/
theorem compactBottomLayerInducingIsotypicEquiv_form
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (τ : LeviCompactType B)
    (hreal : P.AdjointDefinedOverReal)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
    (v w : τ.isotypic Z.coaction) :
    Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
        (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ v : U)
        (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ w : U) =
      bZ.toForm (v : Z.V) (w : Z.V) := by
  have h := Q.compactBottomLayerCoefficientUntwist_form hC hB Z φ hreal bZ
    (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ v)
    (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ w)
  exact h.symm.trans (congrArg₂ (fun x y : Z.V ↦ bZ.toForm x y)
    (Q.compactBottomLayerInducingIsotypicEquiv_untwist hC hB Z φ τ v)
    (Q.compactBottomLayerInducingIsotypicEquiv_untwist hC hB Z φ τ w))

end ClassicalFPP.ProperThetaStableParabolic
