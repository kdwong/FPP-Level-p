import ClassicalFPP.SectionFourTrivialLaurentCircleInvariant
import ClassicalFPP.SectionFourCompactMatrixCovariance
import ClassicalFPP.SectionFourTrivialWallRotation

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable {n : ℕ} (i j : Fin n)
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] A

/-- Characters restrict to the paired circle by the difference of
their two exponents. -/
def pairedLaurentRestriction :
    DiagonalLaurentCoordinate (Fin n) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1) :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ
    { toFun := fun β _ ↦ β i - β j
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp only [Pi.add_apply]; abel }

private theorem pairedLaurentRestriction_monomial (β : Fin n → ℤ) :
    pairedLaurentRestriction i j (diagonalLaurentMonomial β) =
      diagonalLaurentMonomial (fun _ : Fin 1 ↦ β i - β j) := by
  unfold pairedLaurentRestriction diagonalLaurentMonomial
  rw [AddMonoidAlgebra.mapDomainBialgHom_single]
  rfl

private theorem pairedLaurentRestriction_exponent :
    (diagonalLaurentExponent 0).comp (pairedLaurentRestriction i j).toCoalgHom.toLinearMap =
      diagonalLaurentExponent i - diagonalLaurentExponent j := by
  ext β : 1
  apply LinearMap.ext
  intro t
  have hs : (AddMonoidAlgebra.single β t : DiagonalLaurentCoordinate (Fin n)) =
      t • diagonalLaurentMonomial β := by simp [diagonalLaurentMonomial]
  change diagonalLaurentExponent 0 (pairedLaurentRestriction i j (AddMonoidAlgebra.single β t)) =
    (diagonalLaurentExponent i - diagonalLaurentExponent j) (AddMonoidAlgebra.single β t)
  rw [hs, map_smul, map_smul, map_smul, LinearMap.sub_apply,
    pairedLaurentRestriction_monomial]
  simp only [diagonalLaurentExponent_monomial, Int.cast_sub]

def pairedAxisValues (z : ℂˣ) : Fin n → ℂˣ :=
  fun l ↦ if l = i then z else if l = j then z⁻¹ else 1

private theorem pairedLaurentRestriction_evaluation (hij : i ≠ j) (z : ℂˣ) :
    (diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp (pairedLaurentRestriction i j).toAlgHom =
      diagonalLaurentEvaluation n (pairedAxisValues i j z) := by
  apply AlgHom.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single β t =>
    have hmon (γ : Fin n → ℤ) : ∏ l : Fin n,
        (((pairedAxisValues i j z l) ^ γ l : ℂˣ) : ℂ) =
        (((z ^ (γ i - γ j) : ℂˣ)) : ℂ) := by
      classical
      rw [_root_.zpow_sub, Units.val_mul, ← _root_.inv_zpow]
      have hf (l : Fin n) :
          (((pairedAxisValues i j z l) ^ γ l : ℂˣ) : ℂ) =
          (if l = i then ((z ^ γ i : ℂˣ) : ℂ) else 1) *
            (if l = j then (((z⁻¹) ^ γ j : ℂˣ) : ℂ) else 1) := by
        by_cases hi : l = i
        · subst l; simp [pairedAxisValues,hij]
        · by_cases hj : l = j
          · subst l; simp [pairedAxisValues,hij.symm]
          · simp [pairedAxisValues,hi,hj]
      simp_rw [hf]
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    have hs {s : ℕ} (γ : Fin s → ℤ) :
        (AddMonoidAlgebra.single γ t : DiagonalLaurentCoordinate (Fin s)) =
          t • diagonalLaurentMonomial γ := by simp [AddMonoidAlgebra.smul_single]
    rw [hs]
    change diagonalLaurentEvaluation 1 (fun _ ↦ z) (pairedLaurentRestriction i j
      (t • diagonalLaurentMonomial β)) = diagonalLaurentEvaluation n (pairedAxisValues i j z)
        (t • diagonalLaurentMonomial β)
    simp only [map_smul, pairedLaurentRestriction_monomial, diagonalLaurentEvaluation_monomial,
      Fin.prod_univ_one, hmon]

private theorem nativePairedCircle_differential {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (v : V) :
    let φ := (pairedLaurentRestriction i j).comp (lemma47NativeDiagonalCoordinate n)
    LinearMap.tensorComponent (diagonalLaurentExponent 0)
      ((corestrictRationalComodule φ.toCoalgHom c).coact v) =
    originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) v := by
  intro φ
  let R := lemma47NativeDiagonalCoordinate n
  have hd (l : Fin n) :
      LinearMap.tensorComponent ((diagonalLaurentExponent l).comp R.toCoalgHom.toLinearMap) (c.coact v) =
        originalCompactMatrixAction n c (Matrix.single l l 1) v := by
    let D := coordinateTangentMap R (diagonalLaurentTangent l)
    let X := (originalNativeCompactLieEquiv n) ((originalCompactTangentEquiv n).symm D)
    have hX : X = Matrix.single l l 1 := lemma47NativeDiagonalCoordinate_tangent n l
    rw [← hX, ← diagonalLaurentTangent_functional, ← coordinateTangentMap_functional]
    change LinearMap.tensorComponent (tangentFunctional B D) (c.coact v) =
      LinearMap.tensorComponent (tangentFunctional B
        (originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm
          ((originalNativeCompactLieEquiv n) ((originalCompactTangentEquiv n).symm D))))) (c.coact v)
    rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
  change LinearMap.tensorComponent (diagonalLaurentExponent 0)
    (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  change LinearMap.tensorComponent (((diagonalLaurentExponent 0).comp
    (pairedLaurentRestriction i j).toCoalgHom.toLinearMap).comp R.toCoalgHom.toLinearMap)
    (c.coact v) = _
  rw [pairedLaurentRestriction_exponent, LinearMap.sub_comp]
  let v₀ := c.coact v
  let D := LinearMap.tensorComponent (R := ℂ) (M := V) (N := B)
  let f := (diagonalLaurentExponent i).comp R.toCoalgHom.toLinearMap
  let g := (diagonalLaurentExponent j).comp R.toCoalgHom.toLinearMap
  let ρ := originalCompactMatrixAction n c
  change D (f - g) v₀ = ρ (Matrix.single i i 1 - Matrix.single j j 1) v
  calc
    _ = D f v₀ - D g v₀ := LinearMap.congr_fun (map_sub D f g) v₀
    _ = ρ (Matrix.single i i 1) v - ρ (Matrix.single j j 1) v :=
      congrArg₂ (· - ·) (hd i) (hd j)
    _ = _ := (LinearMap.congr_fun (map_sub ρ _ _) v).symm

/-- The paired diagonal point acts by the Laurent character of a
vector with the corresponding infinitesimal eigenvalue. -/
theorem nativePairedCircle_at_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (hij : i ≠ j) (z : ℂˣ) (v : V) (q : ℤ)
    (hv : originalCompactMatrixAction n c
      (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) v = (q : ℂ) • v) :
    atPoint (lemma47NativeDiagonalPoint n (pairedAxisValues i j z)) c v =
      ((z ^ q : ℂˣ) : ℂ) • v := by
  let R := lemma47NativeDiagonalCoordinate n
  let φ := (pairedLaurentRestriction i j).comp R
  let e := corestrictRationalComodule φ.toCoalgHom c
  have he : LinearMap.tensorComponent (diagonalLaurentExponent 0) (e.coact v) = (q : ℂ) • v :=
    (nativePairedCircle_differential i j c v).trans hv
  have hco : e.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial (fun _ : Fin 1 ↦ q) := by
    apply diagonalLaurent_coact_of_eigen
    intro l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    exact he
  have hpoint : atPoint (diagonalLaurentEvaluation 1 (fun _ ↦ z)) e v = ((z ^ q : ℂˣ) : ℂ) • v := by
    change LinearMap.tensorComponent (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap (e.coact v) = _
    rw [hco, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
      diagonalLaurentEvaluation_monomial, Fin.prod_univ_one]
  rw [pairCoordinate_corestrict_atPoint] at hpoint
  change atPoint (((diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp
    (pairedLaurentRestriction i j).toAlgHom).comp R.toAlgHom) c v = _ at hpoint
  rw [pairedLaurentRestriction_evaluation i j hij] at hpoint
  exact hpoint

/-- Stability under the difference of two native diagonal directions
implies stability under the associated paired diagonal point. -/
theorem nativePairedCircle_stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : RationalRepresentation A V) (U : Submodule ℂ V)
    (hij : i ≠ j)
    (hU : ∀ v ∈ U, originalCompactMatrixAction n c
      (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) v ∈ U)
    (z : ℂˣ) (v : V) (hv : v ∈ U) :
    atPoint (lemma47NativeDiagonalPoint n (pairedAxisValues i j z)) c v ∈ U := by
  let R := lemma47NativeDiagonalCoordinate n
  let φ := (pairedLaurentRestriction i j).comp R
  let e := corestrictRationalComodule φ.toCoalgHom c
  have h := lieStable_atLaurentOne e U
    (fun x hx ↦ nativePairedCircle_differential i j c x ▸ hU x hx) z v hv
  rw [pairCoordinate_corestrict_atPoint φ c] at h
  change atPoint (((diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp
    (pairedLaurentRestriction i j).toAlgHom).comp R.toAlgHom) c v ∈ U at h
  rw [pairedLaurentRestriction_evaluation i j hij] at h
  exact h

private theorem point_conjugate_stable
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (p q : G) (U : Submodule ℂ V)
    (h : ∀ x ∈ U.comap (ρ p), ρ q x ∈ U.comap (ρ p))
    (x : V) (hx : x ∈ U) : ρ (p * q * p⁻¹) x ∈ U := by
  have h₁ : ρ p⁻¹ x ∈ U.comap (ρ p) := by
    change ρ p (ρ p⁻¹ x) ∈ U
    simpa only [Representation.self_inv_apply] using hx
  have h₂ := h (ρ p⁻¹ x) h₁
  change ρ p (ρ q (ρ p⁻¹ x)) ∈ U at h₂
  simpa only [map_mul ρ, Module.End.mul_apply, mul_assoc] using h₂

/-- The same implication holds in any conjugate diagonal frame. -/
theorem nativePairedCircle_stable_inFrame {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : RationalRepresentation A V) (U : Submodule ℂ V)
    (hij : i ≠ j) (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hU : ∀ v ∈ U, originalCompactMatrixAction n c
      (g.val * (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) * (g⁻¹).val) v ∈ U)
    (z : ℂˣ) (v : V) (hv : v ∈ U) :
    let p := lemma47NativePointOfMatrix n g
    atPoint (p * toConv (lemma47NativeDiagonalPoint n (pairedAxisValues i j z)) * p⁻¹).ofConv c v ∈ U := by
  intro p
  let ρ := pointRepresentation c
  let W := U.comap (ρ p)
  have hW (v : V) (hv : v ∈ W) :
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) v ∈ W := by
    change atPoint (lemma47NativePointOfMatrix n g).ofConv c
      (originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) v) ∈ U
    rw [← originalCompactMatrixAction_conjugate_atPoint n c g]
    exact hU _ hv
  let q := toConv (lemma47NativeDiagonalPoint n (pairedAxisValues i j z))
  exact point_conjugate_stable ρ p q U (nativePairedCircle_stable i j c W hij hW z) v hv

/-- The coordinate rotation supported on the two indicated axes. -/
def pairedNativeRotation (a b : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + (a - 1) • (Matrix.single i i 1 + Matrix.single j j 1) -
    b • (Matrix.single j i 1 - Matrix.single i j 1)

/-- Stability under the skew generator implies stability under all
complex algebraic rotations in the indicated coordinate plane. -/
theorem nativeRotation_stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : RationalRepresentation A V) (U : Submodule ℂ V)
    (hij : i ≠ j)
    (hU : ∀ v ∈ U, originalCompactMatrixAction n c
      (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) v ∈ U)
    (a b : ℂ) (hab : a ^ 2 + b ^ 2 = 1)
    (q : Matrix.GeneralLinearGroup (Fin n) ℂ) (hq : q.val = pairedNativeRotation i j a b)
    (v : V) (hv : v ∈ U) :
    atPoint (lemma47NativePointOfMatrix n q).ofConv c v ∈ U := by
  classical
  let label (l : Fin n) := decide (l = i ∨ l = j)
  have hlabel : label i = label j := by simp [label]
  obtain ⟨g,hg⟩ := exists_matrixBlockPoint_rotation_conjugation label i j hij hlabel
  let G := matrixBlockPointsEmbedding label g
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.single j i 1 - Matrix.single i j 1
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1 - Matrix.single j j 1
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1 + Matrix.single j j 1
  have hX : G.val * H * (G⁻¹).val = -Complex.I • X := by
    have hh : (G⁻¹).val * X * G.val = Complex.I • H := hg
    have he : G.val * (Complex.I • H) * (G⁻¹).val = X := by
      rw [← hh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, G.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, G.mul_inv, Matrix.mul_one]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (-Complex.I) • M) he
    have hi : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hi, one_smul] using h
  have hP : G.val * P = P * G.val := by
    have hp : P = Matrix.diagonal fun l ↦ if label l then (1 : ℂ) else 0 := by
      ext u w
      by_cases huw : u = w
      · subst w
        by_cases hui : u = i
        · subst u
          simp [P, label, Matrix.single_apply, hij.symm]
        · by_cases huj : u = j
          · subst u
            simp [P, label, Matrix.single_apply, hij]
          · have hi : i ≠ u := Ne.symm hui
            have hj : j ≠ u := Ne.symm huj
            simp [P, label, Matrix.single_apply, hui, huj, hi, hj]
      · have hi : ¬(i = u ∧ i = w) := fun h ↦ huw (h.1.symm.trans h.2)
        have hj : ¬(j = u ∧ j = w) := fun h ↦ huw (h.1.symm.trans h.2)
        simp [P, Matrix.single_apply, hi,hj,Matrix.diagonal_apply_ne _ huw]
    rw [hp]
    ext u w
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : label u = label w
    · rw [h, mul_comm]
    · change (matrixBlockPointsEmbedding label g).val u w * _ =
        _ * (matrixBlockPointsEmbedding label g).val u w
      rw [matrixBlockPointsEmbedding_apply, dif_neg h, zero_mul, mul_zero]
  let z : ℂˣ :=
    ⟨a - Complex.I * b, a + Complex.I * b, by
      calc
        (a - Complex.I * b) * (a + Complex.I * b) = a ^ 2 + b ^ 2 := by
          linear_combination -b ^ 2 * Complex.I_sq
        _ = 1 := hab, by
      rw [mul_comm]
      calc
        (a - Complex.I * b) * (a + Complex.I * b) = a ^ 2 + b ^ 2 := by
          linear_combination -b ^ 2 * Complex.I_sq
        _ = 1 := hab⟩
  have hz : Matrix.diagonal (fun l ↦ ((pairedAxisValues i j z l : ℂˣ) : ℂ)) =
      1 + (a - 1) • P + (-Complex.I * b) • H := by
    ext l k
    by_cases h : l = k
    · subst k
      by_cases hi : l = i <;> by_cases hj : l = j <;>
        simp_all [pairedAxisValues,z,P,H,Matrix.single_apply,Matrix.one_apply,eq_comm] <;> ring
    · have hi : ¬(i = l ∧ i = k) := fun he ↦ h (he.1.symm.trans he.2)
      have hj : ¬(j = l ∧ j = k) := fun he ↦ h (he.1.symm.trans he.2)
      simp [P,H,Matrix.single_apply,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,hi,hj]
  let p := lemma47NativePointOfMatrix n G
  let q₀ := toConv (lemma47NativeDiagonalPoint n (pairedAxisValues i j z))
  let N := (originalNativeSymplecticMatrixCoordinates n).points
  have hq₀ : (N q₀).val = Matrix.diagonal (fun l ↦ ((pairedAxisValues i j z l : ℂˣ) : ℂ)) :=
    (lemma47NativeCompactHopfEquiv_atPoint n q₀).symm.trans
      (lemma47NativeDiagonalPoint_matrix n (pairedAxisValues i j z))
  have hq' : p * q₀ * p⁻¹ = lemma47NativePointOfMatrix n q := by
    apply lemma47NativePoint_injective n
    change N (p * q₀ * p⁻¹) = N (lemma47NativePointOfMatrix n q)
    have hpG : N p = G := lemma47NativePointOfMatrix_apply n G
    have hqq : N (lemma47NativePointOfMatrix n q) = q := lemma47NativePointOfMatrix_apply n q
    rw [map_mul N, map_mul N, map_inv N, hpG, hqq]
    apply Units.ext
    change G.val * (N q₀).val * (G⁻¹).val = q.val
    rw [hq₀,hz,hq, pairedNativeRotation]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      G.mul_inv, hP, Matrix.mul_assoc P G.val (G⁻¹).val, hX, smul_smul, Matrix.mul_one]
    have hh : (-Complex.I * b) * -Complex.I = -b := by
      linear_combination b * Complex.I_sq
    rw [hh, neg_smul, sub_eq_add_neg]
    abel
  have h := nativePairedCircle_stable_inFrame i j c U hij G
    (fun u hu ↦ by
      change originalCompactMatrixAction n c (G.val * H * (G⁻¹).val) u ∈ U
      rw [hX, map_smul, LinearMap.smul_apply]
      exact U.smul_mem _ (hU u hu)) z v hv
  change atPoint (p * q₀ * p⁻¹).ofConv c v ∈ U at h
  rwa [hq'] at h

end ClassicalFPP.SectionFour
