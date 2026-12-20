import ClassicalFPP.SectionFourLemma47CompactCoordinate
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.CoordinateKernelUniversalFactor
import ClassicalFPP.TangentHopfQuotient
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The rational compact subgroup represents the split stabilizer. -/

noncomputable section

open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
  TauCeti.GeneralLinear
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem lemma47FormIdeal_le_ker
    {k : ℕ} {S : Type} [CommRing S] [Algebra ℝ S]
    (J : Matrix (Fin k) (Fin k) ℝ)
    (g : Matrix.GeneralLinearGroup (Fin k) S)
    (hg : g.val * J.map (algebraMap ℝ S) * g.val.transpose = J.map (algebraMap ℝ S)) :
    (bilinearStabilizerHopfIdeal J).toIdeal ≤
      RingHom.ker (generalLinearToPoint (R := ℝ) k g).ofConv.toRingHom := by
  let q := Ideal.Quotient.mkₐ ℝ (bilinearStabilizerHopfIdeal J).toIdeal
  let ev := bilinearStabilizerEval S J g hg
  let f := (generalLinearToPoint (R := ℝ) k g).ofConv
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ k
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) S ↦ M i j)
      (map_bilinearStabilizerGenericMatrix_eval S J g hg)
    change ev (q (genericMatrix ℝ k i j)) = g.val i j at h
    change ev (q (genericMatrix ℝ k i j)) = f (genericMatrix ℝ k i j)
    exact h.trans (by simpa only [genericMatrix_apply] using
      (generalLinearToPoint_apply (R := ℝ) k g i j).symm)
  intro x hx
  change f x = 0
  rw [← AlgHom.congr_fun he x]
  change ev (q x) = 0
  rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

variable {n : ℕ} (d : Fin n → ℝ)
  {S : Type} [CommRing S] [Algebra ℝ S]

local notation "O" => lemma47SplitCompactCoordinate d
local notation "Idx" => Fin n ⊕ Fin n
local notation "F" => toSymplecticBlocks n S
  ((lemma47SplitForm d).map (algebraMap ℝ S))

private theorem lemma47CompactIdeal_le_ker
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (lemma47SplitCompactHopfIdeal d).toIdeal ≤
      RingHom.ker
        (generalLinearToPoint (R := ℝ) (n + n)
          (compactCoordinateFullUnit n X hX)).ofConv.toRingHom := by
  let ev := compactCoordinateEval n X hX hO
  let f := (generalLinearToPoint (R := ℝ) (n + n)
    (compactCoordinateFullUnit n X hX)).ofConv
  have he : ev.comp (compactSymplecticQuotient n).hom.toAlgHom = f := by
    unfold ev compactCoordinateEval compactSymplecticQuotient
    exact Ideal.Quotient.liftₐ_comp _ _ _
  rw [lemma47SplitCompactHopfIdeal, TauCeti.HopfIdeal.sup_toIdeal]
  refine sup_le ?_ ?_
  · intro x hx
    change f x = 0
    rw [← AlgHom.congr_fun he x]
    change ev ((Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x) = 0
    rw [show (Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · apply lemma47FormIdeal_le_ker
    let E := toSymplecticBlocks n S
    have ht : E (compactCoordinateFullUnit n X hX).val.transpose =
        (E (compactCoordinateFullUnit n X hX).val).transpose :=
      (Matrix.transpose_reindex _ _ _).symm
    apply E.injective
    rw [map_mul, map_mul, ht, compactCoordinateFullUnit_blocks]
    exact hF

/-- Every symplectic orthogonal matrix preserving the selected real
split form defines a point of the full compact stabilizer quotient. -/
def lemma47SplitCompactEval
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) : O →ₐ[ℝ] S :=
  Ideal.Quotient.liftₐ (lemma47SplitCompactHopfIdeal d).toIdeal
    (generalLinearToPoint (R := ℝ) (n + n)
      (compactCoordinateFullUnit n X hX)).ofConv
    (lemma47CompactIdeal_le_ker d X hX hO hF)

private def lemma47SplitCompactGenericMatrix : Matrix Idx Idx O :=
  toSymplecticBlocks n O ((genericMatrix ℝ (n + n)).map
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℝ (n + n)) (lemma47SplitCompactHopfIdeal d)).hom)

theorem lemma47SplitCompactEval_matrix
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (lemma47SplitCompactGenericMatrix d).map
      (lemma47SplitCompactEval d X hX hO hF) = X := by
  ext i j
  change (lemma47SplitCompactEval d X hX hO hF)
    ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℝ (n + n)) (lemma47SplitCompactHopfIdeal d)).hom
      (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j))) = X i j
  change (generalLinearToPoint (R := ℝ) (n + n)
    (compactCoordinateFullUnit n X hX)).ofConv
      (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j)) = X i j
  rw [genericMatrix_apply, generalLinearToPoint_apply]
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactCoordinateFullUnit_blocks n X hX)

variable {T : Type} [CommRing T] [Algebra ℂ T]

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] O
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)

/-- The complex defining matrix of the full split stabilizer. -/
def lemma47SplitCompactComplexGenericMatrix : Matrix Idx Idx B :=
  (lemma47SplitCompactGenericMatrix d).map Algebra.TensorProduct.includeRight

theorem lemma47SplitCompactComplexGenericMatrix_restriction :
    (compactComplexDefiningMatrix n).map (lemma47SplitCompactComplexRestriction d).toAlgHom =
      lemma47SplitCompactComplexGenericMatrix d := by
  ext i j
  change (1 : ℂ) ⊗ₜ[ℝ] (lemma47SplitCompactRestriction d).hom
      ((compactSymplecticQuotient n).hom
        (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j))) =
    (1 : ℂ) ⊗ₜ[ℝ] (CommHopfAlgCat.mkQuotient
      (coordinateHopfAlgebra ℝ (n + n)) (lemma47SplitCompactHopfIdeal d)).hom
        (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j))
  exact congrArg (fun z : O ↦ (1 : ℂ) ⊗ₜ[ℝ] z)
    (CommHopfAlgCat.quotientMapOfLe_mk (coordinateHopfAlgebra ℝ (n + n))
      (le_sup_left : compactSymplecticHopfIdeal n ≤ lemma47SplitCompactHopfIdeal d)
      (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j)))

/-- A complex algebraic point of the original compact group that fixes
the actual central split element factors through the full compact
stabilizer quotient. -/
theorem exists_lemma47SplitCompact_factor
    (p : A →ₐ[ℂ] T)
    (hp : Commute ((compactComplexDefiningMatrix n).map p)
      ((symplecticComplexification H).val.map
        (algebraMap ℂ T))) :
    ∃ e : B →ₐ[ℂ] T,
      e.comp (lemma47SplitCompactComplexRestriction d).toAlgHom = p := by
  let X := (compactComplexDefiningMatrix n).map p
  have hX : X ∈ Matrix.symplecticGroup (Fin n) T :=
    SymplecticGroup.map_mem
      (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic n)) p
  have hO : X.transpose * X = 1 := by
    have h := congrArg (fun M : Matrix Idx Idx A ↦ M.map p)
      (compactComplexDefiningMatrix_orthogonal n)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero p) (map_one p)] using h
  have hReal :
      (symplecticComplexification H).val.map
          (algebraMap ℂ T) =
        (lemma47OriginalSplitElement d).val.map (algebraMap ℝ T) := by
    rw [symplecticComplexification_tmul, one_smul]
    ext i j
    change algebraMap ℂ T ((lemma47OriginalSplitElement d).val i j : ℂ) =
      algebraMap ℝ T ((lemma47OriginalSplitElement d).val i j)
    exact IsScalarTower.algebraMap_apply ℝ ℂ T _
  have hBlock : toSymplecticBlocks n T
      ((lemma47SplitForm d).map (algebraMap ℝ T)) =
        (lemma47OriginalSplitElement d).val.map (algebraMap ℝ T) := by
    change toSymplecticBlocks n T
      (((toSymplecticBlocks n ℝ).symm (lemma47OriginalSplitElement d).val).map
        (algebraMap ℝ T)) = _
    rw [← toSymplecticBlocks_map]
    exact congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ T))
      ((toSymplecticBlocks n ℝ).apply_symm_apply (lemma47OriginalSplitElement d).val)
  have hF : X * toSymplecticBlocks n T
      ((lemma47SplitForm d).map (algebraMap ℝ T)) * X.transpose =
        toSymplecticBlocks n T
          ((lemma47SplitForm d).map (algebraMap ℝ T)) := by
    rw [hBlock]
    exact (orthogonal_preserves_form_iff_commute _ _ hO).mpr (hReal ▸ hp)
  let eR : O →ₐ[ℝ] T := lemma47SplitCompactEval d X hX hO hF
  let e : B →ₐ[ℂ] T := AlgHom.liftEquiv ℝ ℂ O T eR
  have heMatrix : (lemma47SplitCompactComplexGenericMatrix d).map e = X := by
    ext i j
    change e ((1 : ℂ) ⊗ₜ[ℝ] lemma47SplitCompactGenericMatrix d i j) = X i j
    dsimp only [e]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact congrArg (fun M : Matrix Idx Idx T ↦ M i j)
      (lemma47SplitCompactEval_matrix d X hX hO hF)
  have he : e.comp (lemma47SplitCompactComplexRestriction d).toAlgHom = p := by
    apply compactComplexCoordinate_ext n
    rw [← lemma47SplitCompactComplexGenericMatrix_restriction,
      Matrix.map_map] at heMatrix
    exact heMatrix
  exact ⟨e, he⟩

/-- The complexified quotient by the full compact split-element
stabilizer has exactly the adjoint fixing ideal as its kernel. Thus the
disconnected components are retained scheme-theoretically. -/
theorem lemma47SplitCompactComplexRestriction_kernel :
    RingHom.ker
        (lemma47SplitCompactComplexRestriction d).toAlgHom.toRingHom =
      originalAdjointStabilizerIdeal n H := by
  apply coordinate_kernel_eq_of_factors
  · apply (originalAdjointStabilizerIdeal_le_ker_iff n H _).mpr
    exact lemma47SplitAmbientPair_adjoint_fixes_split d
  · intro T _ _ p hp
    have hfix := (originalAdjointStabilizerIdeal_le_ker_iff n
      H p).mp hp
    have hcomm := (originalAdjoint_specialize_fixed_iff n p
      H).mp hfix
    exact exists_lemma47SplitCompact_factor d p hcomm


local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K" => originalSymplecticCartanPair n
local notation "r" => lemma47SplitCompactComplexRestriction d

local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ g := isKilling_complexification

/-- The restriction to the split stabilizer remains surjective after
extension of scalars. -/
theorem lemma47SplitCompactComplexRestriction_surjective : Function.Surjective (r) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
      obtain ⟨y, rfl⟩ := lemma47SplitCompactRestriction_surjective d x
      exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

/-- A compact restriction whose defining matrix fixes the split element
factors through the full compact stabilizer as a bialgebra morphism. -/
theorem exists_lemma47SplitCompactBialg_factor
    {E : Type} [CommRing E] [Bialgebra ℂ E] (p : A →ₐc[ℂ] E)
    (hp : Commute ((compactComplexDefiningMatrix n).map p.toAlgHom)
      ((symplecticComplexification H).val.map (algebraMap ℂ E))) :
    ∃ f : B →ₐc[ℂ] E, f.comp r = p := by
  obtain ⟨q, hq⟩ := exists_lemma47SplitCompact_factor d p.toAlgHom hp
  have he (x : A) : q (r x) = p x := AlgHom.congr_fun hq x
  let f := BialgHom.ofAlgHom q (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective d y
    change Bialgebra.counitAlgHom ℂ E (q (r x)) = Bialgebra.counitAlgHom ℂ B (r x)
    rw [he]
    exact (AlgHom.congr_fun (BialgHom.counitAlgHom_comp p) x).trans
      (AlgHom.congr_fun (BialgHom.counitAlgHom_comp r) x).symm) (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective d y
    change Algebra.TensorProduct.map q q (Bialgebra.comulAlgHom ℂ B (r x)) =
      Bialgebra.comulAlgHom ℂ E (q (r x))
    have hr : Bialgebra.comulAlgHom ℂ B (r x) =
        Algebra.TensorProduct.map (r).toAlgHom (r).toAlgHom (Bialgebra.comulAlgHom ℂ A x) :=
      (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom r) x).symm
    rw [he, hr]
    change ((Algebra.TensorProduct.map q q).comp
      (Algebra.TensorProduct.map (r).toAlgHom (r).toAlgHom)) (Bialgebra.comulAlgHom ℂ A x) = _
    rw [← Algebra.TensorProduct.map_comp, hq]
    exact AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom p) x)
  exact ⟨f, by ext x; exact he x⟩

/-- A refinement of the signed eigenspaces induces the restriction
from the full coarse compact stabilizer to the full fine stabilizer. -/
theorem exists_lemma47SplitCompactRestriction_of_refinement (c : Fin n → ℝ)
    (href : ∀ i j : Idx,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j) :
    ∃ f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] B,
      f.comp (lemma47SplitCompactComplexRestriction c) = r := by
  let w : (Fin n → ℝ) → Idx → ℝ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
  let X := (compactComplexDefiningMatrix n).map (r).toAlgHom
  have hdiag (a : Fin n → ℝ) :
      (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement a)).val.map
        (algebraMap ℂ B) = Matrix.diagonal (fun i ↦ algebraMap ℝ B (w a i)) := by
    rw [lemma47ComplexSplitElement_matrix, Matrix.diagonal_map (map_zero _)]
    exact congrArg Matrix.diagonal (funext fun i ↦
      (IsScalarTower.algebraMap_apply ℝ ℂ B (w a i)).symm)
  have hd : Commute X (Matrix.diagonal (fun i ↦ algebraMap ℝ B (w d i))) := by
    rw [← hdiag d]
    exact (originalAdjoint_specialize_fixed_iff n (r).toAlgHom H).mp
      (lemma47SplitAmbientPair_adjoint_fixes_split d)
  have hc : Commute X ((symplecticComplexification
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement c)).val.map (algebraMap ℂ B)) := by
    rw [hdiag c]
    exact (commute_realDiagonal_iff_support (w c) X).mpr (fun i j h ↦
      (commute_realDiagonal_iff_support (w d) X).mp hd i j (h ∘ href i j))
  exact exists_lemma47SplitCompactBialg_factor c r hc

/-- The signed equality classes determine the full rational compact
Levi, with its specified restriction from the original compact pair. -/
theorem exists_lemma47SplitCompactEquiv_of_same_blocks (c : Fin n → ℝ)
    (h : ∀ i j : Idx,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j) :
    ∃ E : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c),
      E.toBialgHom.comp r = lemma47SplitCompactComplexRestriction c := by
  let q := lemma47SplitCompactComplexRestriction c
  obtain ⟨f, hf⟩ := exists_lemma47SplitCompactRestriction_of_refinement c d (fun i j ↦ (h i j).mpr)
  obtain ⟨back, hback⟩ := exists_lemma47SplitCompactRestriction_of_refinement d c (fun i j ↦ (h i j).mp)
  have hF (x : A) : f (r x) = q x := DFunLike.congr_fun hf x
  have hG (x : A) : back (q x) = r x := DFunLike.congr_fun hback x
  have hgf : back.comp f = BialgHom.id ℂ B := by
    ext x
    obtain ⟨y, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective d x
    change back (f (r y)) = r y
    rw [hF, hG]
  have hfg : f.comp back = BialgHom.id ℂ (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) := by
    ext x
    obtain ⟨y, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective c x
    change f (back (q y)) = q y
    rw [hG, hF]
  exact ⟨BialgEquiv.ofBialgHom f back hfg hgf, hf⟩

private theorem splitCompact_tangentFunctional_kills_kernel
    (D : AlgebraicGroupLieAlgebra ℂ A) (hD : ⁅(K).inclusion D, H⁆ = 0) :
    LinearMap.ker (r).toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional A D) := by
  let δ := tangentFunctional A D
  let v := (compactOriginalAdjoint n).coact H - H ⊗ₜ[ℂ] (1 : A)
  let a (f : Module.Dual ℂ g) := TensorProduct.lid ℂ A (f.rTensor A v)
  have hpart : LinearMap.tensorComponent δ v = 0 := by
    have h1 : δ 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    dsimp only [v]
    rw [map_sub, LinearMap.tensorComponent_tmul, h1, zero_smul, sub_zero]
    exact ((K).adjoint_differential D H).trans hD
  have ha (f : Module.Dual ℂ g) : δ (a f) = 0 := by
    have h : δ.comp ((TensorProduct.lid ℂ A).toLinearMap.comp (f.rTensor A)) =
        f.comp (LinearMap.tensorComponent δ) := by
      apply TensorProduct.ext'
      intro x y
      change δ (f x • y) = f (δ y • x)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    exact (LinearMap.congr_fun h v).trans (by rw [LinearMap.comp_apply, hpart, map_zero])
  intro x hx
  apply LinearMap.mem_ker.mpr
  have hk : x ∈ RingHom.ker (r).toAlgHom.toRingHom := LinearMap.mem_ker.mp hx
  rw [lemma47SplitCompactComplexRestriction_kernel] at hk
  change x ∈ Ideal.span (Set.range a) at hk
  clear hx
  change δ x = 0
  induction hk using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact ha f
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul x y hy' hy =>
      have hz : r y = 0 :=
        show y ∈ RingHom.ker (r).toAlgHom.toRingHom from
          (lemma47SplitCompactComplexRestriction_kernel d).symm ▸ hy'
      have hε : Coalgebra.counit (R := ℂ) y = 0 :=
        (CoalgHomClass.counit_comp_apply (r) y).symm.trans (by rw [hz, map_zero])
      change δ (x * y) = 0
      rw [tangentFunctional_mul, hε, hy, mul_zero, mul_zero, add_zero]

/-- Every compact tangent vector that commutes with the split element
is the image of a tangent vector of its algebraic compact stabilizer. -/
theorem lemma47SplitCompactTangent_lift
    (D : AlgebraicGroupLieAlgebra ℂ A) (hD : ⁅(K).inclusion D, H⁆ = 0) :
    ∃ E : AlgebraicGroupLieAlgebra ℂ B, coordinateTangentMap (r) E = D := by
  obtain ⟨E, hE⟩ := exists_tangentFunctional_descend (r)
    (lemma47SplitCompactComplexRestriction_surjective d) D
    (splitCompact_tangentFunctional_kills_kernel d D hD)
  exact ⟨E, tangentFunctional_injective
    ((coordinateTangentMap_functional (r) E).trans hE)⟩

/-- In the ambient complexified symplectic Lie algebra, the compact
tangent of the split stabilizer is the intersection of the compact
and parabolic tangents. -/
theorem lemma47SplitCompactTangent_range :
    (lemma47SplitAmbientPair d).inclusion.range =
      (K).inclusion.range ⊓ lemma47OriginalSplitParabolicLie n d := by
  ext X
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨⟨coordinateTangentMap (r) D, rfl⟩,
      lemma47OriginalSplitLevi_le_parabolic n d
        (lemma47SplitAmbientPair_inclusion_mem_levi d D)⟩
  · rintro ⟨⟨D, rfl⟩, hp⟩
    let e := symplecticComplexification (I := Fin n)
    let X := (K).inclusion D
    have hX : e X = compactDefiningSymplecticLieHom n D := e.apply_symm_apply _
    have hk : e X ∈ lemma47CompactMatrixLie := by
      apply (mem_lemma47CompactMatrixLie (e X)).mpr
      have hh := (compactDefiningSymplecticLieHom_mem_range_iff n (e X)).mp ⟨D, hX.symm⟩
      exact (neg_eq_iff_eq_neg.mp hh)
    have hL := lemma47_parabolic_inf_compact_le_levi d
      (show e X ∈ lemma47SplitParabolicMatrixLie (S := ℂ) d ⊓ lemma47CompactMatrixLie from ⟨hp, hk⟩)
    have hc := (lemma47SplitLeviMatrixLie_iff_commute d _).mp hL
    rw [← lemma47ComplexSplitElement_matrix d] at hc
    have hz : ⁅X, H⁆ = 0 := by
      apply e.injective
      apply Subtype.ext
      change (e ⁅X, H⁆).val = (e 0).val
      rw [LieEquiv.map_lie, map_zero]
      exact sub_eq_zero.mpr hc.eq
    obtain ⟨E, hE⟩ := lemma47SplitCompactTangent_lift d D hz
    exact ⟨E, congrArg ((K).inclusion) hE⟩

/-- The matrix points of the compact split stabilizer over a complex
algebra. -/
abbrev lemma47SplitCompactMatrixPoints (T : Type) [CommRing T] [Algebra ℂ T] :=
  {X : Matrix Idx Idx T //
    X ∈ Matrix.symplecticGroup (Fin n) T ∧ X.transpose * X = 1 ∧
      Commute X ((symplecticComplexification H).val.map (algebraMap ℂ T))}

/-- The defining matrix identifies the points of the full rational
compact group with the orthogonal symplectic matrices centralizing
the split element over every complex algebra. -/
def lemma47SplitCompactPointsEquiv :
    (B →ₐ[ℂ] T) ≃ lemma47SplitCompactMatrixPoints d T := by
  let f (p : B →ₐ[ℂ] T) : lemma47SplitCompactMatrixPoints d T := by
    let q := p.comp (r).toAlgHom
    have hq : originalAdjointStabilizerIdeal n H ≤ RingHom.ker q.toRingHom := by
      rw [← lemma47SplitCompactComplexRestriction_kernel d]
      intro u hu
      change p ((r) u) = 0
      rw [show (r) u = 0 from hu, map_zero]
    let X := (compactComplexDefiningMatrix n).map q
    have hX : X ∈ Matrix.symplecticGroup (Fin n) T :=
      SymplecticGroup.map_mem
        (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic n)) q
    have hO : X.transpose * X = 1 := by
      have h := congrArg (fun M : Matrix Idx Idx A ↦ M.map q)
        (compactComplexDefiningMatrix_orthogonal n)
      simpa only [Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_one _ (map_zero q) (map_one q)] using h
    have hc := (originalAdjoint_specialize_fixed_iff n q H).mp
      ((originalAdjointStabilizerIdeal_le_ker_iff n H q).mp hq)
    exact ⟨X, hX, hO, hc⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    have h : p.comp (r).toAlgHom = q.comp (r).toAlgHom := by
      apply compactComplexCoordinate_ext n
      exact congrArg Subtype.val hpq
    apply AlgHom.ext
    intro z
    obtain ⟨u, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective d z
    exact AlgHom.congr_fun h u
  · intro X
    let q := compactComplexCoordinateEval n X.val X.property.1 X.property.2.1
    have hm := compactComplexCoordinateEval_matrix n X.val X.property.1 X.property.2.1
    have hc : Commute ((compactComplexDefiningMatrix n).map q)
        ((symplecticComplexification H).val.map (algebraMap ℂ T)) :=
      hm.symm ▸ X.property.2.2
    obtain ⟨p, hp⟩ := exists_lemma47SplitCompact_factor d q hc
    refine ⟨p, Subtype.ext ?_⟩
    change (compactComplexDefiningMatrix n).map (p.comp (r).toAlgHom) = X.val
    rw [hp]
    exact hm

@[simp] theorem lemma47SplitCompactPointsEquiv_matrix (p : B →ₐ[ℂ] T) :
    (lemma47SplitCompactPointsEquiv d p).val =
      (lemma47SplitCompactComplexGenericMatrix d).map p := by
  change (compactComplexDefiningMatrix n).map (p.comp (r).toAlgHom) = _
  rw [← lemma47SplitCompactComplexGenericMatrix_restriction, Matrix.map_map]
  rfl

end ClassicalFPP.SectionFour
