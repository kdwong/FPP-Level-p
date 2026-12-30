import AlgebraicFPP.Symplectic.ProjectedAction
import ClassicalFPP.SectionFourCentralOrdinaryPlanePair
import ClassicalFPP.SectionFourPlaneDiscreteRationalIrreducible

/-! Irreducibility of each actual ordinary-Levi discrete plane. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem discreteModule_reflection (k : ℕ) (hk : 0 < k) :
    atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalModule k hk).coaction =
      planeDiscreteReflection := by
  rw [planeDiscreteRationalModule_coaction, planeDiscreteRationalCompact_reflection]

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- Every traceless plane element lifts to the actual ordinary Levi. -/
theorem centralOrdinaryDerivedPlaneProjection_surjective
    (q : Fin (n - s)) (hq : q.val < s) :
    Function.Surjective (centralOrdinaryDerivedPlaneProjection s hs q hq) := by
  intro X
  let e : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm
  let F : centralOrdinaryFiberLieAlgebras s hs := Pi.single q (e.symm X.val)
  refine ⟨F, ?_⟩
  have hF : F q = e.symm X.val := Pi.single_eq_same q _
  have hp : centralOrdinaryPlaneLieProjection s hs q hq F = X.val := by
    change e (F q) = X.val
    rw [hF, e.apply_symm_apply]
  change planeTracelessProjection
    (centralOrdinaryPlaneLieProjection s hs q hq F) = X
  rw [hp]
  apply Subtype.ext
  have ht : X.val 0 0 + X.val 1 1 = 0 := by
    have h := X.property
    change Matrix.trace X.val = 0 at h
    simpa only [Matrix.trace_fin_two] using h
  ext i l
  fin_cases i <;> fin_cases l <;> simp [planeTracelessProjection] <;> linear_combination ht

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O

private theorem fiberPoint_coefficient
    (K : centralOrdinaryCompactFiberGroups s hs ℂ) (q : Fin (n - s)) :
    (centralOrdinaryComplexFiberCoefficient s hs q).map
      (centralOrdinaryCompactComplexFiberPoint s hs K) = (K q).val := by
  let p := centralOrdinaryCompactFiberRealizationPoint s hs (fun q ↦ (K q).val)
    (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (K q).property)
  have h := (centralOrdinaryRealFiberCoefficient_map s hs p q).trans
    (centralOrdinaryCompactFiberRealizationPoint_fiber s hs ℂ _ _ q)
  rw [centralOrdinaryComplexFiberCoefficient_baseChange]
  ext i l
  change (centralOrdinaryCompactComplexFiberPoint s hs K)
    ((1 : ℂ) ⊗ₜ[ℝ] centralOrdinaryRealFiberCoefficient s hs q i l) = (K q).val i l
  rw [centralOrdinaryCompactComplexFiberPoint, AlgHom.liftEquiv_tmul, one_smul]
  exact congrFun (congrFun h i) l

/-- The full actual compact ordinary Levi contains a reflection
interchanging the two isotropic axes of the prescribed plane. -/
theorem centralOrdinaryPlane_reflection_point
    (q : Fin (n - s)) (hq : q.val < s) :
    ∃ p : B →ₐ[ℂ] ℂ,
      p.comp (centralOrdinaryPlaneIsotropicCoordinate s hs q hq).toAlgHom =
        planeOrthogonalReflectionPoint := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hR : R.transpose * R = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]
  let e := centralOrdinaryPlaneIndex s hs q hq
  let U := Matrix.reindexRingEquiv ℂ e
  let Kq : Matrix.orthogonalGroup {i : Fin n // centralSplitAxis s hs i = q} ℂ :=
    ⟨U R, (Matrix.mem_orthogonalGroup_iff' _ _).mpr (by
      have h := congrArg U hR
      rw [map_mul, map_one] at h
      have ht : U R.transpose = (U R).transpose := by rfl
      rw [ht] at h
      exact h)⟩
  let K : centralOrdinaryCompactFiberGroups s hs ℂ := Pi.mulSingle q Kq
  let p := centralOrdinaryCompactComplexFiberPoint s hs K
  refine ⟨p, ?_⟩
  have hA : (centralOrdinaryPlaneCompactCoefficient s hs q hq).map p = R := by
    have h := fiberPoint_coefficient s hs K q
    rw [show K q = Kq by simp only [K, Pi.mulSingle_eq_same]] at h
    ext i l
    have he := congrFun (congrFun h (e i)) (e l)
    change p (centralOrdinaryComplexFiberCoefficient s hs q (e i) (e l)) =
      R (e.symm (e i)) (e.symm (e l)) at he
    change p (centralOrdinaryComplexFiberCoefficient s hs q (e i) (e l)) = R i l
    simpa only [Equiv.symm_apply_apply] using he
  apply Langlands.ClassicalAndExceptionalGroups.bilinearStabilizerCoordinate_ext
  change (planeOrthogonalGenericMatrix.map (centralOrdinaryPlaneIsotropicCoordinate s hs q hq)).map p =
    planeOrthogonalGenericMatrix.map planeOrthogonalReflectionPoint
  rw [centralOrdinaryPlaneIsotropicCoordinate_matrix, Matrix.map_mul, Matrix.map_mul,
    hA, planeOrthogonalReflectionPoint_matrix]
  have hc (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      (Z.map (algebraMap ℂ B)).map p = Z := by
    ext i l
    exact p.commutes (Z i l)
  rw [hc, hc]
  ext i l
  fin_cases i <;> fin_cases l <;>
    norm_num [planeIsotropicChangeInverse, planeIsotropicChange, R,
      planeOrthogonalIsotropicForm, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

variable {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual full compact reflection and the surjective traceless
Lie projection preserve the established discrete-series irreducibility. -/
theorem centralOrdinaryDiscretePlaneModule_irreducible
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) :
    (centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).IsIrreducible := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let D := centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk
  letI : TauCeti.Comodule ℂ B planeDiscreteCarrier := D.coaction
  change Nontrivial planeDiscreteCarrier ∧
    ∀ S : TauCeti.Subcomodule ℂ B planeDiscreteCarrier,
      (∀ X v, v ∈ S → planeDiscreteLieAction k
        (centralOrdinaryDerivedPlaneProjection s hs q hq X) v ∈ S) → S = ⊥ ∨ S = ⊤
  refine ⟨?_, ?_⟩
  · change Nontrivial planeDiscreteCarrier
    infer_instance
  intro S hS
  by_cases hzero : S = ⊥
  · exact Or.inl hzero
  right
  apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
  apply planeDiscreteJointIrreducible k hk S.toSubmodule
  · intro v hv
    obtain ⟨X, hX⟩ := centralOrdinaryDerivedPlaneProjection_surjective s hs q hq planeH
    have h := hS X v hv
    change planeDiscreteLieAction k (centralOrdinaryDerivedPlaneProjection s hs q hq X) v ∈ S at h
    rwa [hX, planeDiscreteLieAction_H] at h
  · intro v hv
    obtain ⟨X, hX⟩ := centralOrdinaryDerivedPlaneProjection_surjective s hs q hq planeE
    have h := hS X v hv
    change planeDiscreteLieAction k (centralOrdinaryDerivedPlaneProjection s hs q hq X) v ∈ S at h
    rwa [hX, planeDiscreteLieAction_E] at h
  · intro v hv
    obtain ⟨X, hX⟩ := centralOrdinaryDerivedPlaneProjection_surjective s hs q hq planeF
    have h := hS X v hv
    change planeDiscreteLieAction k (centralOrdinaryDerivedPlaneProjection s hs q hq X) v ∈ S at h
    rwa [hX, planeDiscreteLieAction_F] at h
  · intro v hv
    obtain ⟨p, hp⟩ := centralOrdinaryPlane_reflection_point s hs q hq
    have h := S.rid_lTensor_coact_mem p.toLinearMap hv
    have he : atPoint p D.coaction v = planeDiscreteReflection v := by
      unfold D centralOrdinaryDiscretePlaneModule
      rw [projectedModule_atPoint, hp]
      exact LinearMap.congr_fun (discreteModule_reflection k hk) v
    change atPoint p D.coaction v ∈ S at h
    rw [he] at h
    exact h
  · exact TauCeti.Subcomodule.ne_bot_iff.mp hzero

end ClassicalFPP.SectionFour
