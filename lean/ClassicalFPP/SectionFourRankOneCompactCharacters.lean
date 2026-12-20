import ClassicalFPP.SectionFourLemma47DiagonalAction
import ClassicalFPP.SectionFourCentralFineCharacters
import ClassicalFPP.RationalTwist

/-! The characters of the original rank-one algebraic compact group and
their restrictions to the finite inducing Cartan. -/

noncomputable section

open Matrix LieAlgebra TauCeti.Comodule TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionFour

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_sp
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "A₀" => compactSymplecticCoordinateAlgebra 1
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ZeroSignCoordinateAlgebra 1
local notation "T" => DiagonalLaurentCoordinate (Fin 1)
local notation "η" => lemma47NativeCompactHopfEquiv 1
local notation "φ" => lemma47NativeDiagonalCoordinate 1

private def mapCompactGroupLike {C D : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    (f : C →ₐc[ℂ] D) : GroupLike ℂ C →* GroupLike ℂ D where
  toFun c := ⟨f c.val, c.isGroupLikeElem_val.map f⟩
  map_one' := GroupLike.val_injective (map_one f)
  map_mul' c d := GroupLike.val_injective (map_mul f c.val d.val)

/-- The generator of the character lattice of the native rank-one
compact torus, in the original compact coordinate algebra. -/
def rankOneNativeCharacter : GroupLike ℂ A :=
  mapCompactGroupLike (η).toBialgHom
    ⟨genericMatrix ℂ 1 0 0, by
      constructor
      · have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) (map_counit_genericMatrix ℂ 1)
        simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply_eq] using h
      · have h := congrArg
          (fun M : Matrix (Fin 1) (Fin 1) (_ ⊗[ℂ] _) ↦ M 0 0) (map_comul_genericMatrix ℂ 1)
        simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h⟩

private theorem rankOneNativeCharacter_val :
    (rankOneNativeCharacter : A) = (η).toBialgHom (genericMatrix ℂ 1 0 0) := rfl

private def rankOneLaurentCharacter : Multiplicative ℤ →* GroupLike ℂ T where
  toFun k := ⟨diagonalLaurentMonomial (fun _ : Fin 1 ↦ k.toAdd),
    AddMonoidAlgebra.isGroupLikeElem_single_one _⟩
  map_one' := GroupLike.val_injective (by
    change diagonalLaurentMonomial (0 : Fin 1 → ℤ) = (1 : T)
    rfl)
  map_mul' a b := GroupLike.val_injective (by
    change diagonalLaurentMonomial ((fun _ : Fin 1 ↦ a.toAdd) + (fun _ ↦ b.toAdd)) =
      diagonalLaurentMonomial (fun _ : Fin 1 ↦ a.toAdd) *
        diagonalLaurentMonomial (fun _ : Fin 1 ↦ b.toAdd)
    simp only [AddMonoidAlgebra.single_mul_single, mul_one])

private theorem rankOneNativeCharacter_laurent_one :
    mapCompactGroupLike φ (rankOneNativeCharacter) = rankOneLaurentCharacter (Multiplicative.ofAdd 1) := by
  apply GroupLike.val_injective
  change φ (rankOneNativeCharacter : A) = diagonalLaurentMonomial (fun _ : Fin 1 ↦ 1)
  rw [rankOneNativeCharacter_val]
  change φ ((η) (genericMatrix ℂ 1 0 0)) = _
  rw [lemma47NativeDiagonalCoordinate_apply]
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) T ↦ M 0 0) (diagonalLaurentGLCoordinate_matrix 1)
  have he : (Pi.single 0 1 : Fin 1 → ℤ) = fun _ ↦ 1 := by funext i; fin_cases i; simp
  simpa only [Matrix.map_apply, diagonalLaurentMatrix, Matrix.diagonal_apply_eq, he] using h

theorem rankOneNativeCharacter_laurent (k : ℤ) :
    φ (((rankOneNativeCharacter) ^ k : GroupLike ℂ A) : A) =
      diagonalLaurentMonomial (fun _ : Fin 1 ↦ k) := by
  have h := (mapCompactGroupLike φ).map_zpow rankOneNativeCharacter k
  rw [rankOneNativeCharacter_laurent_one, ← map_zpow, ← Int.ofAdd_mul, one_mul] at h
  exact congrArg (GroupLike.val : GroupLike ℂ T → T) h

theorem rankOneNativeCharacter_sign :
    zeroSignRestriction 1 (rankOneNativeCharacter : A) = zeroSignCoordinate 1 0 := by
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) A ↦ M 0 0) (centralNativeCompactCoordinateMatrix 1)
  have h' := congrArg (fun M : Matrix (Fin 1) (Fin 1) B ↦ M 0 0) (zeroSignRestriction_native_matrix 1)
  have hη : (η).toBialgHom (genericMatrix ℂ 1 0 0) = ((compactUniversalCayleyMatrix 1).toBlocks₂₂) 0 0 := by
    change (centralNativeCompactCoordinateEquiv 1) (genericMatrix ℂ 1 0 0) = _
    exact h
  rw [rankOneNativeCharacter_val, hη]
  simpa only [Matrix.map_apply, Matrix.diagonal_apply_eq] using h'

private def rankOneSignCharacter : Multiplicative ℤ →* GroupLike ℂ B where
  toFun k := ⟨MonoidAlgebra.of ℂ (ZeroSignCharacters 1)
    (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (k.toAdd : ZMod 2))), MonoidAlgebra.isGroupLikeElem_of _⟩
  map_one' := GroupLike.val_injective (by
    change MonoidAlgebra.of ℂ (ZeroSignCharacters 1) 1 = (1 : B)
    exact map_one _)
  map_mul' m n := GroupLike.val_injective (by
    change MonoidAlgebra.of ℂ (ZeroSignCharacters 1)
        (Multiplicative.ofAdd (fun _ : Fin 1 ↦ ((m * n).toAdd : ZMod 2))) =
      MonoidAlgebra.of ℂ (ZeroSignCharacters 1)
        (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (m.toAdd : ZMod 2))) *
      MonoidAlgebra.of ℂ (ZeroSignCharacters 1)
        (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (n.toAdd : ZMod 2)))
    rw [← map_mul]
    apply congrArg (MonoidAlgebra.of ℂ (ZeroSignCharacters 1))
    apply congrArg (Multiplicative.ofAdd : (Fin 1 → ZMod 2) → ZeroSignCharacters 1)
    funext i
    exact Int.cast_add m.toAdd n.toAdd)

theorem rankOneNativeCharacter_restriction (k : ℤ) :
    zeroSignRestriction 1 (((rankOneNativeCharacter) ^ k : GroupLike ℂ A) : A) =
      MonoidAlgebra.of ℂ (ZeroSignCharacters 1) (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (k : ZMod 2))) := by
  let f := mapCompactGroupLike (zeroSignRestriction 1)
  have h₁ : f rankOneNativeCharacter = rankOneSignCharacter (Multiplicative.ofAdd 1) := by
    apply GroupLike.val_injective
    change zeroSignRestriction 1 (rankOneNativeCharacter : A) = _
    rw [rankOneNativeCharacter_sign]
    have he : (Pi.single 0 1 : Fin 1 → ZMod 2) = fun _ ↦ 1 := by funext i; fin_cases i; simp
    change MonoidAlgebra.of ℂ (ZeroSignCharacters 1) (Multiplicative.ofAdd (Pi.single 0 1)) =
      MonoidAlgebra.of ℂ (ZeroSignCharacters 1)
        (Multiplicative.ofAdd (fun _ : Fin 1 ↦ ((1 : ℤ) : ZMod 2)))
    simp only [he, Int.cast_one]
  have h := f.map_zpow rankOneNativeCharacter k
  rw [h₁, ← map_zpow, ← Int.ofAdd_mul, one_mul] at h
  exact congrArg (GroupLike.val : GroupLike ℂ B → B) h

/-- Two native compact characters restrict to the same finite inducing
character precisely when their integer exponents have the same parity. -/
theorem rankOneNativeCharacter_restriction_eq_iff (k l : ℤ) :
    zeroSignRestriction 1 (((rankOneNativeCharacter) ^ k : GroupLike ℂ A) : A) =
      zeroSignRestriction 1 (((rankOneNativeCharacter) ^ l : GroupLike ℂ A) : A) ↔ k % 2 = l % 2 := by
  rw [rankOneNativeCharacter_restriction, rankOneNativeCharacter_restriction]
  constructor
  · intro h
    have he := MonoidAlgebra.of_injective h
    have hc := congrArg (fun e : ZeroSignCharacters 1 ↦ e.toAdd 0) he
    exact (ZMod.intCast_eq_intCast_iff' k l 2).mp hc
  · intro h
    have he := (ZMod.intCast_eq_intCast_iff' k l 2).mpr h
    simp only [he]

/-- For the original rank-one compact group every point is already a
native diagonal point. Consequently the diagonal coordinate restriction
is injective in rank one. -/
theorem rankOneNativeDiagonalCoordinate_injective : Function.Injective φ := by
  intro x y hxy
  apply compactCoordinateAlgebraicPointsSeparate 1
  intro p
  let M := (originalNativeSymplecticMatrixCoordinates 1).points (WithConv.toConv p)
  let z : Fin 1 → ℂˣ := fun _ ↦ M.det
  let q := lemma47NativeDiagonalPoint 1 z
  have hm : M.val = Matrix.diagonal (fun i ↦ (z i : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.diagonal_apply_eq, z]
    exact (Matrix.det_unique M.val).symm
  have he : p = q := by
    have hmat := (lemma47NativeCompactHopfEquiv_atPoint 1 (WithConv.toConv p)).trans
      (hm.trans (lemma47NativeDiagonalPoint_matrix 1 z).symm)
    have hη : p.comp (η).toAlgEquiv.toAlgHom = q.comp (η).toAlgEquiv.toAlgHom := by
      apply coordinateHopfAlgebra_algHom_ext ℂ 1
      intro i j
      exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M i j) hmat
    apply AlgHom.ext
    intro f
    obtain ⟨g, rfl⟩ := (η).surjective f
    exact AlgHom.congr_fun hη g
  rw [he]
  exact congrArg (diagonalLaurentEvaluation 1 z) hxy

section WeightSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (c : RationalRepresentation A₀ V)

/-- The native compact Cartan generator divided by the imaginary unit,
in the original rank-one compact coordinates. -/
def rankOneNativeCompactCartan : Module.End ℂ V :=
  originalCompactMatrixAction 1 c (Matrix.single 0 0 1)

theorem rankOneNativeCompactCartan_apply (v : V) :
    rankOneNativeCompactCartan c v = LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
      ((corestrictRationalComodule (φ).toCoalgHom c).coact v) := by
  let D := coordinateTangentMap φ (diagonalLaurentTangent (0 : Fin 1))
  let E := originalCompactTangentEquiv 1
  let F := originalNativeCompactLieEquiv 1
  unfold rankOneNativeCompactCartan
  rw [← lemma47NativeDiagonalCoordinate_tangent 1 0]
  change LinearMap.tensorComponent (tangentFunctional A (E (F.symm (F (E.symm D))))) (c.coact v) = _
  rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
  change _ = LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
    (TensorProduct.map LinearMap.id (φ).toCoalgHom.toLinearMap (c.coact v))
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  have hD : tangentFunctional A D =
      (diagonalLaurentExponent (0 : Fin 1)).comp (φ).toCoalgHom.toLinearMap :=
    (coordinateTangentMap_functional φ (diagonalLaurentTangent (0 : Fin 1))).trans
      (congrArg (fun f : T →ₗ[ℂ] ℂ ↦ f.comp (φ).toCoalgHom.toLinearMap)
        (diagonalLaurentTangent_functional (0 : Fin 1)))
  exact congrArg (fun f : A →ₗ[ℂ] ℂ ↦ LinearMap.tensorComponent f (c.coact v)) hD

/-- The full compact coaction of a rank-one integer weight vector is the
corresponding power of the actual native character. -/
theorem rankOneNativeCompactCartan_eigenspace_iff (k : ℤ) (v : V) :
    v ∈ (rankOneNativeCompactCartan c).eigenspace (k : ℂ) ↔
      c.coact v = v ⊗ₜ[ℂ] (((rankOneNativeCharacter) ^ k : GroupLike ℂ A) : A) := by
  let d := corestrictRationalComodule (φ).toCoalgHom c
  have hk : (φ).toLinearMap (↑(rankOneNativeCharacter ^ k) : A) =
      diagonalLaurentMonomial (fun _ : Fin 1 ↦ k) := rankOneNativeCharacter_laurent k
  constructor
  · intro hv
    have hd : d.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial (fun _ : Fin 1 ↦ k) := by
      apply diagonalLaurent_coact_of_eigen
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [← rankOneNativeCompactCartan_apply c v]
      exact Module.End.mem_eigenspace_iff.mp hv
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := V) (φ).toLinearMap
      rankOneNativeDiagonalCoordinate_injective
    change d.coact v = _
    rw [LinearMap.lTensor_tmul, hk]
    exact hd
  · intro hv
    apply Module.End.mem_eigenspace_iff.mpr
    rw [rankOneNativeCompactCartan_apply]
    change LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
      ((φ).toLinearMap.lTensor V (c.coact v)) = _
    rw [hv, LinearMap.lTensor_tmul, hk,
      LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial]

/-- The integer compact weights exhaust every rational module for the
original rank-one compact group. -/
theorem rankOneNativeCompactCartan_span :
    (⨆ k : ℤ, (rankOneNativeCompactCartan c).eigenspace (k : ℂ)) = ⊤ := by
  let L := ⨆ k : ℤ, (rankOneNativeCompactCartan c).eigenspace (k : ℂ)
  change L = ⊤
  by_contra h
  have hq : L.mkQ ≠ 0 := by
    intro hz
    apply h
    rw [← Submodule.ker_mkQ L, hz, LinearMap.ker_zero]
  obtain ⟨β, v, hv, he⟩ := diagonalLaurent_detects_weight
    (corestrictRationalComodule (φ).toCoalgHom c) L.mkQ hq
  have hm : v ∈ (rankOneNativeCompactCartan c).eigenspace (β 0 : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [rankOneNativeCompactCartan_apply, he, LinearMap.tensorComponent_tmul,
      diagonalLaurentExponent_monomial]
  exact hv (Submodule.Quotient.mk_eq_zero L |>.mpr (Submodule.mem_iSup_of_mem (β 0) hm))

end WeightSpace

end ClassicalFPP.SectionFour
