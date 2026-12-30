import AlgebraicFPP.Symplectic.PlanePresentation
import ClassicalFPP.SectionFourLemma47ComplexPlaneSemidirect
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.SectionFourPlaneRationalPair
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne

noncomputable section

open Matrix WithConv Representation TauCeti.Comodule Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "J" => planeOrthogonalIsotropicForm
local notation "M" => planeOrthogonalGenericMatrix
local notation "G" => WithConv (O →ₐ[ℂ] ℂ)
local notation "T" => DiagonalLaurentCoordinate (Fin 1)
local notation "m" q:max => diagonalLaurentMonomial (I := Fin 1) (fun _ ↦ (q : ℤ))

private theorem planeTorus_monomial_inverse : (m 1 : T) * m (-1) = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have h : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (-1 : ℤ)) = 0 := by
    funext i; norm_num
  rw [h]; rfl

private def planeTorusMatrix : Matrix (Fin 2) (Fin 2) T := !![m 1, 0; 0, m (-1)]

private def planeTorusElement : Matrix.GeneralLinearGroup (Fin 2) T :=
  Matrix.GeneralLinearGroup.mk'' planeTorusMatrix (by
    rw [show planeTorusMatrix.det = 1 by
      rw [Matrix.det_fin_two]
      change (m 1 : T) * (m (-1)) - 0 * 0 = 1
      rw [zero_mul, sub_zero, planeTorus_monomial_inverse]]
    exact isUnit_one)

private theorem planeTorusElement_preserves :
    planeTorusElement.val * (J).map (algebraMap ℂ T) * planeTorusElement.val.transpose =
      (J).map (algebraMap ℂ T) := by
  change planeTorusMatrix * (J).map (algebraMap ℂ T) * planeTorusMatrix.transpose = _
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      planeTorusMatrix, planeOrthogonalIsotropicForm,
      planeTorus_monomial_inverse,
      mul_comm (m (-1) : T) (m 1 : T)] <;>
    congr 1 <;> funext a <;> norm_num

private def planeTorusAlgHom : O →ₐ[ℂ] T :=
  bilinearStabilizerEval T J planeTorusElement planeTorusElement_preserves

private theorem planeTorusAlgHom_evaluation (z : Fin 1 → ℂˣ) :
    (diagonalLaurentEvaluation 1 z).comp planeTorusAlgHom = planeOrthogonalDiagonalPoint (z 0) := by
  apply bilinearStabilizerCoordinate_ext ℂ J
  change ((M).map planeTorusAlgHom).map (diagonalLaurentEvaluation 1 z) =
    (M).map (planeOrthogonalDiagonalPoint (z 0))
  rw [planeOrthogonalDiagonalPoint_matrix]
  have hm : (M).map planeTorusAlgHom = planeTorusMatrix :=
    map_bilinearStabilizerGenericMatrix_eval T J planeTorusElement planeTorusElement_preserves
  rw [hm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTorusMatrix, planeOrthogonalDiagonalMatrix, diagonalLaurentEvaluation_monomial,
      Fin.prod_univ_one]

private theorem planeTorusAlgHom_entry (i j : Fin 2) :
    planeTorusAlgHom (M i j) = planeTorusMatrix i j :=
  congrArg (fun X : Matrix (Fin 2) (Fin 2) T ↦ X i j)
    (map_bilinearStabilizerGenericMatrix_eval T J planeTorusElement planeTorusElement_preserves)

/-- The diagonal rotations of the orthogonal plane form the algebraic
Laurent torus with the given isotropic axes. -/
def planeTorusCoordinate : O →ₐc[ℂ] T := by
  refine BialgHom.ofAlgHom planeTorusAlgHom ?_ ?_
  · apply bilinearStabilizerCoordinate_ext ℂ J
    ext i j
    change Coalgebra.counit (R := ℂ) (planeTorusAlgHom (M i j)) = Coalgebra.counit (R := ℂ) (M i j)
    rw [planeTorusAlgHom_entry, planeOrthogonalGenericMatrix_counit]
    have h (q : ℤ) : Coalgebra.counit (R := ℂ) (m q : T) = 1 :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ)
        (fun _ : Fin 1 ↦ q)).counit_eq_one
    fin_cases i <;> fin_cases j <;> simp [planeTorusMatrix, h]
  · apply bilinearStabilizerCoordinate_ext (T ⊗[ℂ] T) J
    ext i j : 1
    change TensorProduct.map planeTorusAlgHom.toLinearMap planeTorusAlgHom.toLinearMap
      (Coalgebra.comul (R := ℂ) (M i j)) = Coalgebra.comul (R := ℂ) (planeTorusAlgHom (M i j))
    rw [planeOrthogonalGenericMatrix_comul, map_sum]
    change (∑ k, planeTorusAlgHom (M i k) ⊗ₜ[ℂ] planeTorusAlgHom (M k j)) = _
    have h (q : ℤ) : Coalgebra.comul (R := ℂ) (m q : T) = m q ⊗ₜ[ℂ] m q :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ)
        (fun _ : Fin 1 ↦ q)).comul_eq_tmul_self
    calc
      _ = ∑ k : Fin 2, planeTorusMatrix i k ⊗ₜ[ℂ] planeTorusMatrix k j :=
        Finset.sum_congr rfl fun k _ ↦
          congrArg₂ (fun a b : T ↦ a ⊗ₜ[ℂ] b) (planeTorusAlgHom_entry i k) (planeTorusAlgHom_entry k j)
      _ = _ := by
        rw [planeTorusAlgHom_entry i j]
        fin_cases i <;> fin_cases j <;> simp [planeTorusMatrix, Fin.sum_univ_two, h]

theorem planeTorusCoordinate_evaluation (z : ℂˣ) :
    (diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp planeTorusCoordinate.toAlgHom =
      planeOrthogonalDiagonalPoint z :=
  planeTorusAlgHom_evaluation (fun _ ↦ z)

section RotationWeights

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The weight space for the character $z\mapsto z^q$ of the algebraic
diagonal torus of the orthogonal plane. -/
def planeTorusWeightSpace (c : TauCeti.Comodule ℂ O V) (q : ℤ) : Submodule ℂ V where
  carrier := {v | ∀ z : ℂˣ, atPoint (planeOrthogonalDiagonalPoint z) c v = ((z ^ q : ℂˣ) : ℂ) • v}
  add_mem' hx hy z := by rw [map_add, hx z, hy z, smul_add]
  zero_mem' z := by rw [map_zero, smul_zero]
  smul_mem' a _ hx z := by rw [map_smul, hx z, smul_smul, smul_smul, mul_comm a]

theorem planeTorusWeightSpace_span (c : TauCeti.Comodule ℂ O V) :
    (⨆ q : ℤ, planeTorusWeightSpace c q) = ⊤ := by
  let W := ⨆ q : ℤ, planeTorusWeightSpace c q
  let d := corestrictRationalComodule planeTorusCoordinate.toCoalgHom c
  by_contra h
  have hf : W.mkQ ≠ 0 := by
    intro hz
    apply h
    change W = ⊤
    rw [← Submodule.ker_mkQ W, LinearMap.ker_eq_top.mpr hz]
  obtain ⟨β, v, hv, hd⟩ := diagonalLaurent_detects_weight d W.mkQ hf
  have hw : v ∈ planeTorusWeightSpace c (β 0) := by
    intro z
    have hpoint := pairCoordinate_corestrict_atPoint planeTorusCoordinate c
      (diagonalLaurentEvaluation 1 (fun _ ↦ z)) v
    rw [planeTorusCoordinate_evaluation] at hpoint
    rw [← hpoint]
    change LinearMap.tensorComponent (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap
      (d.coact v) = _
    rw [hd, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
      diagonalLaurentEvaluation_monomial, Fin.prod_univ_one]
  exact hv (Submodule.Quotient.mk_eq_zero W |>.mpr
    (le_iSup (planeTorusWeightSpace c) (β 0) hw))

/-- Evaluation on the orthogonal plane separates a single rotation
weight whenever evaluation after reflection is determined by evaluation
at the identity. -/
theorem planeTorusWeightSpace_evaluation_injective
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ O V) (ε : V →ₗ[ℂ] E) (R : Module.End ℂ E)
    (hε : ∀ v, (∀ k : G, ε (atPoint k.ofConv c v) = 0) → v = 0)
    (hR : ∀ v, ε (atPoint planeOrthogonalReflectionPoint c v) = R (ε v))
    (q : ℤ) :
    Function.Injective (ε.comp (planeTorusWeightSpace c q).subtype) := by
  let ρ := pointRepresentation c
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply Subtype.ext
  apply hε
  intro k
  have h0 : ε v.val = 0 := hv
  have hw (z : ℂˣ) : ρ (planeComplexDiagonalHom z) v.val = ((z ^ q : ℂˣ) : ℂ) • v.val :=
    v.property z
  obtain ⟨z, h | h⟩ := planeOrthogonalPoint_diagonal_or_reflected k.ofConv
  · change ε (atPoint k.ofConv c v.val) = 0
    rw [h, show atPoint (planeOrthogonalDiagonalPoint z) c v.val = _ from hw z,
      map_smul, h0, smul_zero]
  · have hk : k = planeComplexDiagonalHom z * planeComplexReflection :=
      WithConv.ofConv_injective h
    have hreorder : planeComplexDiagonalHom z * planeComplexReflection =
        planeComplexReflection * planeComplexDiagonalHom z⁻¹ := by
      have hc := planeComplexReflection_conjugates_diagonal z⁻¹
      rw [inv_inv] at hc
      calc
        _ = (planeComplexReflection * planeComplexDiagonalHom z⁻¹ * planeComplexReflection⁻¹) *
              planeComplexReflection := by rw [hc]
        _ = _ := by rw [mul_assoc _ _ planeComplexReflection, inv_mul_cancel, mul_one]
    change ε (ρ k v.val) = 0
    rw [hk, hreorder, map_mul, Module.End.mul_apply, hw, map_smul, map_smul]
    change ((z⁻¹ ^ q : ℂˣ) : ℂ) • ε (atPoint planeOrthogonalReflectionPoint c v.val) = 0
    rw [hR, h0, map_zero, smul_zero]

/-- The half-turn of the fine compact stabilizer excludes all rotation
weights whose parity differs from that of the inducing coefficient. -/
theorem planeTorusWeightSpace_eq_bot_of_halfTurn
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ O V) (ε : V →ₗ[ℂ] E) (R : Module.End ℂ E)
    (hε : ∀ v, (∀ k : G, ε (atPoint k.ofConv c v) = 0) → v = 0)
    (hR : ∀ v, ε (atPoint planeOrthogonalReflectionPoint c v) = R (ε v))
    (a : ℂ)
    (hhalf : ∀ v, ε (atPoint (planeOrthogonalDiagonalPoint (-1)) c v) = a • ε v)
    (q : ℤ) (hq : (((-1 : ℂˣ) ^ q : ℂˣ) : ℂ) ≠ a) :
    planeTorusWeightSpace c q = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have he := hhalf v
  have hweight : atPoint (planeOrthogonalDiagonalPoint (-1)) c v =
      (((-1 : ℂˣ) ^ q : ℂˣ) : ℂ) • v := hv (-1)
  rw [hweight, map_smul, ← sub_eq_zero, ← sub_smul] at he
  have hz : ε v = 0 := (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hq)
  have hinj := planeTorusWeightSpace_evaluation_injective c ε R hε hR q
  have hv0 : (⟨v, hv⟩ : planeTorusWeightSpace c q) = 0 :=
    (injective_iff_map_eq_zero _).mp hinj _ hz
  exact congrArg Subtype.val hv0

end RotationWeights

section FiniteWeightPair

local notation "e" => Pi.basisFun ℂ Bool
local notation "Q" => planeOrthogonalWeightPair
local notation "n" d:max s:max => (if s then (d : ℤ) else -(d : ℤ))

theorem planeOrthogonalWeightPair_atPoint (d : ℕ) (hd : 0 < d)
    (f : O →ₐ[ℂ] ℂ) (s : Bool) :
    atPoint f (Q d hd) (e s) = ∑ t : Bool, f (planeOrthogonalPowerCoefficient d t s) • e t := by
  change LinearMap.tensorComponent f.toLinearMap ((Q d hd).coact (e s)) = _
  rw [planeOrthogonalWeightPair_coact_basis]
  simp only [map_sum, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]

theorem planeOrthogonalWeightPair_diagonal (d : ℕ) (hd : 0 < d) (z : ℂˣ) (s : Bool) :
    atPoint (planeOrthogonalDiagonalPoint z) (Q d hd) (e s) =
      ((z ^ (n d s) : ℂˣ) : ℂ) • e s := by
  rw [planeOrthogonalWeightPair_diagonal_basis]
  cases s <;> simp [_root_.zpow_neg, zpow_natCast]

theorem planeOrthogonalWeightPair_reflection (d : ℕ) (hd : 0 < d) (s : Bool) :
    atPoint planeOrthogonalReflectionPoint (Q d hd) (e s) = e (!s) :=
  planeOrthogonalWeightPair_reflection_basis d hd s

/-- Frobenius reciprocity lifts arbitrary inducing values to each of
the two nonzero rotation weights of the matching parity. The required
compact maps are tested on the half-turn and on the reflection. -/
theorem planeTorusWeightSpace_evaluation_surjective_nonzero
    {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ O V) (ε : V →ₗ[ℂ] E) (a b : ℂ)
    (hb : b * b = 1) (d : ℕ) (hd : 0 < d)
    (ha : ∀ s : Bool, (((-1 : ℂˣ) ^ (n d s) : ℂˣ) : ℂ) = a)
    (hFrob : ∀ (f : (Bool → ℂ) →ₗ[ℂ] E),
      (∀ v, f (atPoint (planeOrthogonalDiagonalPoint (-1)) (Q d hd) v) = a • f v) →
      (∀ v, f (atPoint planeOrthogonalReflectionPoint (Q d hd) v) = b • f v) →
      ∃ F : (Bool → ℂ) →ₗ[ℂ] V,
        (F.rTensor O).comp (Q d hd).coact = c.coact.comp F ∧ ε.comp F = f)
    (s : Bool) :
    Function.Surjective (ε.comp (planeTorusWeightSpace c (n d s)).subtype) := by
  intro v
  let f : (Bool → ℂ) →ₗ[ℂ] E := (e).constr ℂ fun t ↦ if t = s then v else b • v
  have hf (t : Bool) : f (e t) = if t = s then v else b • v :=
    (e).constr_basis ℂ (fun t ↦ if t = s then v else b • v) t
  have hdg (x : Bool → ℂ) :
      f (atPoint (planeOrthogonalDiagonalPoint (-1)) (Q d hd) x) = a • f x := by
    suffices h : f.comp (atPoint (planeOrthogonalDiagonalPoint (-1)) (Q d hd)) = a • f from
      LinearMap.congr_fun h x
    apply (e).ext
    intro t
    change f (atPoint (planeOrthogonalDiagonalPoint (-1)) (Q d hd) (e t)) = a • f (e t)
    rw [planeOrthogonalWeightPair_diagonal, ha, map_smul]
  have hr (x : Bool → ℂ) :
      f (atPoint planeOrthogonalReflectionPoint (Q d hd) x) = b • f x := by
    suffices h : f.comp (atPoint planeOrthogonalReflectionPoint (Q d hd)) = b • f from
      LinearMap.congr_fun h x
    apply (e).ext
    intro t
    change f (atPoint planeOrthogonalReflectionPoint (Q d hd) (e t)) = b • f (e t)
    rw [planeOrthogonalWeightPair_reflection, hf, hf]
    cases s <;> cases t <;> simp [smul_smul, hb]
  obtain ⟨F, hF, hEval⟩ := hFrob f hdg hr
  have hw : F (e s) ∈ planeTorusWeightSpace c (n d s) := by
    intro z
    rw [atPoint_natural (planeOrthogonalDiagonalPoint z) F hF,
      planeOrthogonalWeightPair_diagonal, map_smul]
  refine ⟨⟨F (e s), hw⟩, ?_⟩
  change ε (F (e s)) = v
  rw [show ε (F (e s)) = f (e s) from LinearMap.congr_fun hEval (e s), hf, if_pos rfl]

end FiniteWeightPair

section InfinitesimalWeights

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Laurent tangent at the identity is sent to the compact Cartan
element in the original rank-one Lie algebra. -/
theorem planeTorusCoordinate_tangent_inclusion :
    planeRationalPair.inclusion (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0)) =
      planeH := by
  change tangentFunctional O (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0))
    (M 0 0) • planeH = _
  rw [coordinateTangentMap_functional, diagonalLaurentTangent_functional]
  change diagonalLaurentExponent 0 (planeTorusAlgHom (M 0 0)) • planeH = _
  rw [planeTorusAlgHom_entry]
  change diagonalLaurentExponent 0 (m 1 : T) • planeH = _
  rw [diagonalLaurentExponent_monomial]
  norm_num

/-- In an algebraic orthogonal-plane joint module, a Laurent character
space is exactly its eigenspace for the compact Cartan element. -/
theorem planeTorusWeightSpace_eq_eigenspace (S : Representations planeRationalPair) (q : ℤ) :
    planeTorusWeightSpace S.coaction q = (S.action planeH).eigenspace (q : ℂ) := by
  ext v
  let c := corestrictRationalComodule planeTorusCoordinate.toCoalgHom S.coaction
  have hInf (i : Fin 1) :
      LinearMap.tensorComponent (diagonalLaurentExponent i) (c.coact v) = S.action planeH v := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have h := LinearMap.congr_fun
      (S.differential (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0))) v
    rw [planeTorusCoordinate_tangent_inclusion, coordinateTangentMap_functional,
      diagonalLaurentTangent_functional] at h
    change S.action planeH v =
      LinearMap.tensorComponent ((diagonalLaurentExponent 0).comp planeTorusCoordinate.toCoalgHom.toLinearMap)
        (S.coact v) at h
    change LinearMap.tensorComponent (diagonalLaurentExponent 0)
      (TensorProduct.map LinearMap.id planeTorusCoordinate.toCoalgHom.toLinearMap (S.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, h]
  have hPoint (z : Fin 1 → ℂˣ) :
      LinearMap.tensorComponent (diagonalLaurentEvaluation 1 z).toLinearMap (c.coact v) =
        atPoint (planeOrthogonalDiagonalPoint (z 0)) S.coaction v := by
    have hz : z = fun _ ↦ z 0 := funext fun i ↦ congrArg z (Subsingleton.elim i 0)
    have h := pairCoordinate_corestrict_atPoint planeTorusCoordinate S.coaction
      (diagonalLaurentEvaluation 1 z) v
    rw [show (diagonalLaurentEvaluation 1 z).comp planeTorusCoordinate.toAlgHom =
      planeOrthogonalDiagonalPoint (z 0) from
      (congrArg (fun z' ↦ (diagonalLaurentEvaluation 1 z').comp planeTorusCoordinate.toAlgHom) hz).trans
        (planeTorusCoordinate_evaluation (z 0))] at h
    exact h
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    have hc : c.coact v = v ⊗ₜ[ℂ] m q := by
      apply tensor_eq_of_separatingPoints (diagonalLaurentEvaluation 1) (diagonalLaurentEvaluation_separating 1)
      intro z
      rw [hPoint, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
        diagonalLaurentEvaluation_monomial, Fin.prod_univ_one]
      exact hv (z 0)
    rw [← hInf 0, hc, LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial]
  · intro hv
    have hc := diagonalLaurent_coact_of_eigen c (fun _ ↦ q) v (fun i ↦ (hInf i).trans hv)
    intro z
    rw [← show LinearMap.tensorComponent
      (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap (c.coact v) =
        atPoint (planeOrthogonalDiagonalPoint z) S.coaction v from hPoint (fun _ ↦ z),
      hc, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
      diagonalLaurentEvaluation_monomial, Fin.prod_univ_one]

private theorem planeHalfTurn_zpow_add_even (a r : ℤ) :
    (((-1 : ℂˣ) ^ (a + 2 * r) : ℂˣ) : ℂ) = (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) := by
  rw [_root_.zpow_add, _root_.zpow_mul]
  have h : (-1 : ℂˣ) ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    simpa only [pow_two] using (neg_mul_neg (1 : ℂˣ) 1).trans (one_mul 1)
  rw [h, _root_.one_zpow, mul_one]

private theorem planeHalfTurn_distinguishes_parity (a q : ℤ) (ha : a = 0 ∨ a = 1)
    (hn : ¬∃ r : ℤ, q = a + 2 * r) :
    (((-1 : ℂˣ) ^ q : ℂˣ) : ℂ) ≠ (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) := by
  have he : q = q % 2 + 2 * (q / 2) := by omega
  have hq : q % 2 ≠ a := fun h ↦ hn ⟨q / 2, he.trans (by rw [h])⟩
  calc
    (((-1 : ℂˣ) ^ q : ℂˣ) : ℂ) = (((-1 : ℂˣ) ^ (q % 2) : ℂˣ) : ℂ) :=
      (congrArg (fun z : ℤ ↦ (((-1 : ℂˣ) ^ z : ℂˣ) : ℂ)) he).trans
        (planeHalfTurn_zpow_add_even (q % 2) (q / 2))
    _ ≠ _ := by
      rcases ha with rfl | rfl
      · have hr : q % 2 = 1 := by omega
        rw [hr]
        norm_num
      · have hr : q % 2 = 0 := by omega
        rw [hr]
        norm_num

/-- An evaluation isomorphism on the rotation weights of the inducing
parity provides the compact realization for the algebraic rank-one
transition, with its basis normalized by the inducing evaluation. -/
theorem exists_planeRankOneCompact_basis
    (S : Representations planeRationalPair) (ε : S.V →ₗ[ℂ] ℂ) (R : Module.End ℂ ℂ)
    (hε : ∀ v, (∀ k : G, ε (atPoint k.ofConv S.coaction v) = 0) → v = 0)
    (hR : ∀ v, ε (atPoint planeOrthogonalReflectionPoint S.coaction v) = R (ε v))
    (a : ℤ) (ha : a = 0 ∨ a = 1)
    (hhalf : ∀ v, ε (atPoint (planeOrthogonalDiagonalPoint (-1)) S.coaction v) =
      (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) • ε v)
    (hsurj : ∀ r : ℤ, Function.Surjective
      (ε.comp (planeTorusWeightSpace S.coaction (a + 2 * r)).subtype)) :
    ∃ e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S.V,
      (∀ r, ε (e (rankOneCompactWeightVector r)) = 1) ∧
      (S.action planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a) := by
  apply exists_rankOneCompact_basis_of_evaluation a (S.action planeH) ε
  · simp_rw [← planeTorusWeightSpace_eq_eigenspace S]
    apply top_unique
    rw [← planeTorusWeightSpace_span S.coaction]
    apply iSup_le
    intro q
    by_cases hq : ∃ r : ℤ, q = a + 2 * r
    · obtain ⟨r, rfl⟩ := hq
      exact le_iSup (fun r : ℤ ↦ planeTorusWeightSpace S.coaction (a + 2 * r)) r
    · rw [planeTorusWeightSpace_eq_bot_of_halfTurn S.coaction ε R hε hR _ hhalf q
        (planeHalfTurn_distinguishes_parity a q ha hq)]
      exact bot_le
  · intro r
    rw [← planeTorusWeightSpace_eq_eigenspace S]
    exact ⟨planeTorusWeightSpace_evaluation_injective S.coaction ε R hε hR _, hsurj r⟩

end InfinitesimalWeights

section ZeroWeight

private def planeZeroWeightCoefficient (b : Bool) : O :=
  if b then (M).det else 1

private theorem planeZeroWeightCoefficient_groupLike (b : Bool) :
    IsGroupLikeElem ℂ (planeZeroWeightCoefficient b) := by
  cases b
  · exact IsGroupLikeElem.one
  · exact planeOrthogonalGenericMatrix_det_groupLike

/-- In weight zero the two possible reflection characters are the
trivial character and the determinant of the orthogonal plane. -/
def planeZeroWeightModel (b : Bool) : TauCeti.Comodule ℂ O (Fin 1 → ℂ) :=
  definingMatrixComodule (fun _ _ ↦ planeZeroWeightCoefficient b)
    (fun _ _ ↦ by
      rw [Fin.sum_univ_one, (planeZeroWeightCoefficient_groupLike b).comul_eq_tmul_self])
    (fun i j ↦ by
      rw [(planeZeroWeightCoefficient_groupLike b).counit_eq_one, if_pos (Subsingleton.elim i j)])

private theorem planeZeroWeightModel_atPoint_basis (b : Bool) (p : O →ₐ[ℂ] ℂ) :
    atPoint p (planeZeroWeightModel b) (Pi.basisFun ℂ (Fin 1) 0) =
      p (planeZeroWeightCoefficient b) • Pi.basisFun ℂ (Fin 1) 0 := by
  change LinearMap.tensorComponent p.toLinearMap
    (definingMatrixCoact (fun (_ _ : Fin 1) ↦ planeZeroWeightCoefficient b) (Pi.basisFun ℂ (Fin 1) 0)) = _
  rw [definingMatrixCoact_basis, Fin.sum_univ_one, LinearMap.tensorComponent_tmul]
  rfl

private theorem planeZeroWeightModel_diagonal (b : Bool) (z : ℂˣ) (v : Fin 1 → ℂ) :
    atPoint (planeOrthogonalDiagonalPoint z) (planeZeroWeightModel b) v = v := by
  suffices h : atPoint (planeOrthogonalDiagonalPoint z) (planeZeroWeightModel b) = LinearMap.id from
    LinearMap.congr_fun h v
  apply (Pi.basisFun ℂ (Fin 1)).ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [planeZeroWeightModel_atPoint_basis]
  have hd : planeOrthogonalDiagonalPoint z (M).det = 1 := by
    change (planeOrthogonalDiagonalPoint z).toRingHom (M).det = 1
    rw [RingHom.map_det]
    exact planeComplexDeterminant_diagonal z
  cases b <;> simp [planeZeroWeightCoefficient, hd]

private theorem planeZeroWeightModel_reflection (b : Bool) (v : Fin 1 → ℂ) :
    atPoint planeOrthogonalReflectionPoint (planeZeroWeightModel b) v =
      (if b then (-1 : ℂ) else 1) • v := by
  suffices h : atPoint planeOrthogonalReflectionPoint (planeZeroWeightModel b) =
      (if b then (-1 : ℂ) else 1) • LinearMap.id from LinearMap.congr_fun h v
  apply (Pi.basisFun ℂ (Fin 1)).ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [planeZeroWeightModel_atPoint_basis]
  have hd : planeOrthogonalReflectionPoint (M).det = -1 := by
    change planeOrthogonalReflectionPoint.toRingHom (M).det = -1
    rw [RingHom.map_det]
    exact planeComplexDeterminant_reflection
  cases b <;> simp [planeZeroWeightCoefficient, hd]

/-- The zero rotation weight also admits every inducing value by
compact Frobenius reciprocity, with the specified reflection character. -/
theorem planeTorusWeightSpace_evaluation_surjective_zero
    {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ O V) (ε : V →ₗ[ℂ] E) (b : Bool)
    (hFrob : ∀ (f : (Fin 1 → ℂ) →ₗ[ℂ] E),
      (∀ v, f (atPoint (planeOrthogonalDiagonalPoint (-1)) (planeZeroWeightModel b) v) = f v) →
      (∀ v, f (atPoint planeOrthogonalReflectionPoint (planeZeroWeightModel b) v) =
        (if b then (-1 : ℂ) else 1) • f v) →
      ∃ F : (Fin 1 → ℂ) →ₗ[ℂ] V,
        (F.rTensor O).comp (planeZeroWeightModel b).coact = c.coact.comp F ∧ ε.comp F = f) :
    Function.Surjective (ε.comp (planeTorusWeightSpace c 0).subtype) := by
  intro v
  let e := Pi.basisFun ℂ (Fin 1)
  let f := e.constr ℂ (fun _ ↦ v)
  obtain ⟨F, hF, hi⟩ := hFrob f
    (fun w ↦ by rw [planeZeroWeightModel_diagonal])
    (fun w ↦ by rw [planeZeroWeightModel_reflection, map_smul])
  have hw : F (e 0) ∈ planeTorusWeightSpace c 0 := by
    intro z
    rw [atPoint_natural (planeOrthogonalDiagonalPoint z) F hF, planeZeroWeightModel_diagonal]
    simp
  refine ⟨⟨F (e 0), hw⟩, ?_⟩
  change ε (F (e 0)) = v
  rw [show ε (F (e 0)) = f (e 0) from LinearMap.congr_fun hi (e 0)]
  simp [f]

end ZeroWeight

/-- Compact Frobenius reciprocity at the two generators of the fine
sign group produces the normalized basis in all weights of the
prescribed inducing parity. -/
theorem exists_planeRankOneCompact_basis_of_compactFrobenius
    (S : Representations planeRationalPair) (ε : S.V →ₗ[ℂ] ℂ)
    (a : ℤ) (ha : a = 0 ∨ a = 1) (b : Bool)
    (hε : ∀ v, (∀ k : G, ε (atPoint k.ofConv S.coaction v) = 0) → v = 0)
    (hR : ∀ v, ε (atPoint planeOrthogonalReflectionPoint S.coaction v) =
      (if b then (-1 : ℂ) else 1) • ε v)
    (hhalf : ∀ v, ε (atPoint (planeOrthogonalDiagonalPoint (-1)) S.coaction v) =
      (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) • ε v)
    (hFrob : ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ O U) (f : U →ₗ[ℂ] ℂ),
      (∀ u, f (atPoint (planeOrthogonalDiagonalPoint (-1)) c u) = (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) • f u) →
      (∀ u, f (atPoint planeOrthogonalReflectionPoint c u) = (if b then (-1 : ℂ) else 1) • f u) →
      ∃ F : U →ₗ[ℂ] S.V, (F.rTensor O).comp c.coact = S.coact.comp F ∧ ε.comp F = f) :
    ∃ e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S.V,
      (∀ r, ε (e (rankOneCompactWeightVector r)) = 1) ∧
      (S.action planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a) := by
  let χ : ℂ := if b then -1 else 1
  let R : Module.End ℂ ℂ := χ • LinearMap.id
  apply exists_planeRankOneCompact_basis S ε R hε hR a ha hhalf
  intro r
  let q : ℤ := a + 2 * r
  change Function.Surjective (ε.comp (planeTorusWeightSpace S.coaction q).subtype)
  by_cases hq : q = 0
  · have ha₀ : a = 0 := by dsimp [q] at hq; rcases ha with rfl | rfl <;> omega
    rw [hq]
    apply planeTorusWeightSpace_evaluation_surjective_zero S.coaction ε b
    intro f h1 h2
    apply hFrob (planeZeroWeightModel b) f _ h2
    intro u
    simpa only [ha₀, zpow_zero, Units.val_one, one_smul] using h1 u
  let d : ℕ := q.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr hq
  let s : Bool := decide (0 < q)
  have hqs : (if s then (d : ℤ) else -(d : ℤ)) = q := by
    dsimp [s, d]
    simp only [decide_eq_true_eq]
    split_ifs with h
    · exact Int.natAbs_of_nonneg h.le
    · exact (neg_eq_iff_eq_neg.mpr (Int.ofNat_natAbs_of_nonpos (le_of_not_gt h)))
  rw [← hqs]
  refine planeTorusWeightSpace_evaluation_surjective_nonzero S.coaction ε
    (((-1 : ℂˣ) ^ a : ℂˣ) : ℂ) χ
    (by cases b <;> norm_num [χ]) d hd ?_ ?_ s
  · intro t
    have he : (if t then (d : ℤ) else -(d : ℤ)) = q ∨
        (if t then (d : ℤ) else -(d : ℤ)) = -q := by
      have h := hqs
      split_ifs at h <;> cases t <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
    rcases he with h | h
    · rw [h]
      exact planeHalfTurn_zpow_add_even a r
    · rw [h, show -q = a + 2 * (-r - a) by dsimp [q]; ring]
      exact planeHalfTurn_zpow_add_even a (-r - a)
  · intro f h1 h2
    exact hFrob (planeOrthogonalWeightPair d hd) f h1 h2

end ClassicalFPP.SectionFour.RealPlane
