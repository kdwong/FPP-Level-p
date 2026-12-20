import ClassicalFPP.SectionFourTrivialPlaneOrthogonalGeneration
import ClassicalFPP.SectionFourTrivialNativeCircleInvariant
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalSymmetricPowerDifferential
import ClassicalFPP.SectionFourPlaneDefiningDifferential
import ClassicalFPP.SectionFourPlaneIrreducible
import ClassicalFPP.SectionFourSignSymmetricDual
import ClassicalFPP.SectionFourLemma47Formalization
import ClassicalFPP.SectionFourPlaneDetection
import ClassicalFPP.SectionFourLemma47DeterminantLine
import ClassicalFPP.DeterminantIsotypicUntwist
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open LieModule TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 3) ℝ) := isKilling_sp

local notation "M" => Matrix (Fin 3) (Fin 3) ℂ
local notation "A" => compactSymplecticCoordinateAlgebra 3
local notation "p" g => lemma47NativePointOfMatrix 3 g

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem planeRotation01_paired (a b : ℂ) :
    planeRotation01 a b = pairedNativeRotation 0 1 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation01, pairedNativeRotation, Matrix.single_apply, Matrix.one_apply] <;> ring

private theorem planeRotation02_paired (a b : ℂ) :
    planeRotation02 a b = pairedNativeRotation 0 2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation02, pairedNativeRotation, Matrix.single_apply, Matrix.one_apply] <;> ring

private theorem planeRotation12_paired (a b : ℂ) :
    planeRotation12 a b = pairedNativeRotation 1 2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation12, pairedNativeRotation, Matrix.single_apply, Matrix.one_apply] <;> ring

/-- A subspace stable under the orthogonal Lie algebra in the defining
three-dimensional block is stable under every point of its complex
special orthogonal group. A stable central scalar suffices for the
full orthogonal group. -/
theorem planeNativeSubspace_stable_atOrthogonalPoint
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : RationalRepresentation A V) (U : Submodule ℂ V)
    (hU : ∀ X : compactLie, ∀ v ∈ U, originalCompactMatrixAction 3 c X.val v ∈ U)
    (g : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hg : g.val.transpose * g.val = 1)
    (hdet : g.val.det = 1 ∨
      ∀ v ∈ U, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv c v ∈ U)
    (v : V) (hv : v ∈ U) :
    atPoint (p g).ofConv c v ∈ U := by
  let ρ := pointRepresentation c
  let P := lemma47NativePointOfMatrixHom 3
  let S : Submonoid M :=
    { carrier := {X | ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℂ, g.val = X ∧
        ∀ v ∈ U, ρ (P g) v ∈ U}
      one_mem' := ⟨1,rfl,fun v hv ↦ by simpa only [map_one, Module.End.one_apply] using hv⟩
      mul_mem' := by
        rintro X Y ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
        exact ⟨x * y,rfl,fun v hv ↦ by
          rw [map_mul P, map_mul ρ, Module.End.mul_apply]
          exact hx _ (hy _ hv)⟩ }
  have hS (i j : Fin 3) (hij : i ≠ j) (a b : ℂ) (hab : a ^ 2 + b ^ 2 = 1)
      (q : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hq : q.val = pairedNativeRotation i j a b) :
      pairedNativeRotation i j a b ∈ S := by
    refine ⟨q,hq,fun v hv ↦ nativeRotation_stable i j c U hij ?_ a b hab q hq v hv⟩
    intro v hv
    have h := hU (compactRotation i j) v hv
    change originalCompactMatrixAction 3 c (Matrix.single i j (1 : ℂ) - Matrix.single j i 1) v ∈ U at h
    rw [← neg_sub, map_neg, LinearMap.neg_apply]
    exact U.neg_mem h
  have h01 (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) : planeRotation01 a b ∈ S := by
    let q := Matrix.GeneralLinearGroup.mk'' (planeRotation01 a b) (by
      rw [show (planeRotation01 a b).det = 1 by
        simpa [planeRotation01, Matrix.det_fin_three, pow_two] using h]
      exact isUnit_one)
    rw [planeRotation01_paired]
    exact hS 0 1 (by decide) a b h q (planeRotation01_paired a b)
  have h02 (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) : planeRotation02 a b ∈ S := by
    let q := Matrix.GeneralLinearGroup.mk'' (planeRotation02 a b) (by
      rw [show (planeRotation02 a b).det = 1 by
        simpa [planeRotation02, Matrix.det_fin_three, pow_two] using h]
      exact isUnit_one)
    rw [planeRotation02_paired]
    exact hS 0 2 (by decide) a b h q (planeRotation02_paired a b)
  have h12 (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) : planeRotation12 a b ∈ S := by
    let q := Matrix.GeneralLinearGroup.mk'' (planeRotation12 a b) (by
      rw [show (planeRotation12 a b).det = 1 by
        simpa [planeRotation12, Matrix.det_fin_three, pow_two] using h]
      exact isUnit_one)
    rw [planeRotation12_paired]
    exact hS 1 2 (by decide) a b h q (planeRotation12_paired a b)
  have hm : g.val ∈ S := by
    rcases hdet with h | h
    · exact planeSpecialOrthogonal_mem_closure S h01 h02 h12 g.val hg h
    · exact planeOrthogonal_mem_closure S h01 h02 h12 ⟨-1,rfl,h⟩ g.val hg
  obtain ⟨q,hq,hq'⟩ := hm
  rw [show q = g from Units.ext hq] at hq'
  exact hq' v hv

/-- A nonzero inducing evaluation detects a Lie-irreducible summand
of the active plane compact module. Every such summand is preserved
by the full algebraic orthogonal group when the scalar matrix acts
by a scalar on the ambient active general linear constituent. -/
theorem exists_planeNative_contributing_irreducible
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A V) (f : V →ₗ[ℂ] W) (hf : f ≠ 0)
    (s₀ : ℂ) (hs₀ : ∀ v, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv c v = s₀ • v) :
    let D := (originalCompactMatrixAction 3 c).comp compactLie.incl
    letI : LieRingModule compactLie V := LieRingModule.compLieHom V D
    letI : LieModule ℂ compactLie V := LieModule.compLieHom V D
    ∃ U : LieSubmodule ℂ compactLie V, IsAtom U ∧
      (∃ u ∈ U, f u ≠ 0) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 3) ℂ, g.val.transpose * g.val = 1 →
        ∀ u ∈ U, atPoint (p g).ofConv c u ∈ U := by
  classical
  intro D
  letI : LieRingModule compactLie V := LieRingModule.compLieHom V D
  letI : LieModule ℂ compactLie V := LieModule.compLieHom V D
  let S := ⨆ U : {U : LieSubmodule ℂ compactLie V // IsAtom U}, U.val
  have hS : S = ⊤ := by
    by_contra hn
    obtain ⟨T,hT⟩ := TauCeti.exists_isCompl_of_toLieSubalgebra_eq_top
      (t := compact_sl2) compact_sl2_spans S
    have hT₀ : T ≠ ⊥ := by
      intro h
      exact hn (by simpa only [h, sup_bot_eq] using hT.sup_eq_top)
    obtain ⟨U,hU,hUT⟩ := (eq_bot_or_exists_atom_le T).resolve_left hT₀
    have hUS : U ≤ S := le_iSup (fun U : {U : LieSubmodule ℂ compactLie V // IsAtom U} ↦ U.val)
      ⟨U,hU⟩
    exact hU.ne_bot (disjoint_self.mp (hT.disjoint.mono hUS hUT))
  obtain ⟨U,hU,hfU⟩ : ∃ U : LieSubmodule ℂ compactLie V, IsAtom U ∧ ∃ u ∈ U, f u ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ker_eq_top.mp
    have hs : S.toSubmodule ≤ f.ker := by
      rw [LieSubmodule.iSup_toSubmodule]
      exact iSup_le fun U u hu ↦ h U.val U.property u hu
    simpa only [hS, LieSubmodule.top_toSubmodule, top_le_iff] using hs
  refine ⟨U,hU,hfU,fun g hg u hu ↦ ?_⟩
  exact planeNativeSubspace_stable_atOrthogonalPoint c U.toSubmodule
    (fun X v hv ↦ U.lie_mem (x := X) hv) g hg
      (.inr fun v hv ↦ hs₀ v ▸ U.toSubmodule.smul_mem s₀ hv) u hu

local notation "S" k => Sym[ℂ]^k (Fin 3 → ℂ)
local notation "C" k => symmetricPowerComodule (centralNativeCompactDefining 3)
  (compactCoordinateAlgebraicPointsSeparate 3) k
local notation "D" k => (originalCompactMatrixAction 3 (C k)).comp compactLie.incl

private theorem planeNegUnit_mulVec (v : Fin 3 → ℂ) :
    ((-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ)).val.mulVecLin) v = (-1 : ℂ) • v := by
  change (-(1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ v = (-1 : ℂ) • v
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]

/-- The cyclic highest-weight subspace of the rational symmetric
power realizes the compact degree `k` inside the defining plane
block. Its construction uses the algebraic point action. -/
theorem exists_planeNative_symmetricType (k : ℕ) :
    letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
    letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
    ∃ U : LieSubmodule ℂ compactLie (S k),
      LieModule.IsIrreducible ℂ compactLie U ∧
      (∃ v : U, compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 3) ℂ, g.val.transpose * g.val = 1 →
        ∀ x ∈ U, atPoint (p g).ofConv (C k) x ∈ U := by
  letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
  letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
  let v := planeSymmetricHighest k
  have hD (X : compactLie) (s : ℂ)
      (h : planeDefiningLieHom X planeDefiningHighest = s • planeDefiningHighest) :
      ⁅X,v⁆ = ((k : ℂ) * s) • v := by
    let Y := originalCompactTangentEquiv 3 ((originalNativeCompactLieEquiv 3).symm X.val)
    apply symmetricPower_differential_pure (centralNativeCompactDefining 3)
      (compactCoordinateAlgebraicPointsSeparate 3) k Y planeDefiningHighest s
    change originalCompactMatrixAction 3 (centralNativeCompactDefining 3) X.val planeDefiningHighest = _
    rw [centralNativeCompactDefining_matrixAction]
    rw [planeDefiningLieHom_apply] at h
    exact h
  have P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)) := by
    refine ⟨planeSymmetricHighest_ne_zero k, ?_, ?_⟩
    · simpa only [mul_comm (k : ℂ) 2] using hD cartanH 2 planeDefiningHighest_primitive.lie_h
    · have hE : planeDefiningLieHom raisingE planeDefiningHighest = (0 : ℂ) • planeDefiningHighest := by
        rw [zero_smul]
        exact planeDefiningHighest_primitive.lie_e
      simpa only [mul_zero, zero_smul] using hD raisingE 0 hE
  let U := LieSubmodule.lieSpan ℂ compactLie ({v} : Set (S k))
  let w : U := ⟨v,LieSubmodule.subset_lieSpan (Set.mem_singleton v)⟩
  have hw : compact_sl2.HasPrimitiveVectorWith w (2 * (k : ℂ)) :=
    ⟨fun h ↦ P.ne_zero (congrArg Subtype.val h),Subtype.ext P.lie_h,Subtype.ext P.lie_e⟩
  letI : FiniteDimensional ℂ (S k) :=
    Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) (Fin 3 → ℂ))
      (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (Fin 3 → ℂ)))
  have hscalar (x : S k) :
      atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv (C k) x =
        (-1 : ℂ) ^ k • x := by
    have h : atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv (C k) =
        ((-1 : ℂ) ^ k) • LinearMap.id := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (Fin 3 → ℂ))
      intro y
      rw [symmetricPowerComodule_atPoint, symmetricPowerLinearMap_tprod,
        centralNativeCompactDefining_atPoint_native, lemma47NativePointOfMatrix_apply]
      have hneg : ((-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ)).val.mulVecLin) ∘ y =
          fun i ↦ (-1 : ℂ) • y i := funext fun i ↦ planeNegUnit_mulVec (y i)
      rw [hneg, LinearMap.smul_apply, LinearMap.id_apply]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (SymmetricPower.tprod ℂ (ι := Fin k) («M» := Fin 3 → ℂ)).map_smul_univ
          (fun _ ↦ (-1 : ℂ)) y
    exact LinearMap.congr_fun h x
  refine ⟨U,generated_highest_irreducible (2 * k) v (by simpa using P),⟨w,hw⟩,?_⟩
  intro g hg x hx
  exact planeNativeSubspace_stable_atOrthogonalPoint (C k) U.toSubmodule
    (fun X y hy ↦ U.lie_mem (x := X) hy) g hg
      (.inr fun v hv ↦ hscalar v ▸ U.toSubmodule.smul_mem _ hv) x hx

/-- The determinant twist gives either prescribed scalar sign
while preserving the differentiated orthogonal action. -/
theorem exists_planeNative_symmetricType_with_scalar
    (k : ℕ) (s₀ : ℂ) (hs₀ : s₀ ^ 2 = 1) :
    letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
    letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
    ∃ (U : LieSubmodule ℂ compactLie (S k)) (d : RationalRepresentation A (S k)),
      LieModule.IsIrreducible ℂ compactLie U ∧
      (∃ u : U, compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ))) ∧
      (∀ X : compactLie, originalCompactMatrixAction 3 d X.val =
        originalCompactMatrixAction 3 (C k) X.val) ∧
      (∀ v, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv d v = s₀ • v) ∧
      ∀ (g : Matrix.GeneralLinearGroup (Fin 3) ℂ), g.val.transpose * g.val = 1 →
        ∀ v ∈ U, atPoint (p g).ofConv d v ∈ U := by
  letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
  letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
  obtain ⟨U,hU,hPu,hstab⟩ := exists_planeNative_symmetricType k
  have hsign (x : ℂ) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
    have hh : (x - 1) * (x + 1) = 0 := by linear_combination hx
    exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hk : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let a : ℕ := if s₀ = (-1 : ℂ) ^ k then 0 else 1
  let χ := (centralNativeDeterminant 3) ^ a
  letI := C k
  let d := twist (V := S k) χ
  refine ⟨U,d,hU,hPu,?_ ,?_ ,?_⟩
  · intro X
    apply LinearMap.ext
    intro u
    let Y := originalCompactTangentEquiv 3 ((originalNativeCompactLieEquiv 3).symm X.val)
    change LinearMap.tensorComponent (tangentFunctional _ Y) (d.coact u) =
      LinearMap.tensorComponent (tangentFunctional _ Y) ((C k).coact u)
    have hX := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property
    have ht := congrArg Matrix.trace hX
    rw [Matrix.trace_transpose,Matrix.trace_neg] at ht
    have h₀ : X.val.trace = 0 := by linear_combination (1 / 2 : ℂ) * ht
    have hχ : tangentFunctional _ Y (χ : ℂ ⊗[ℝ] A) = 0 := by
      change tangentFunctional _ Y (↑((centralNativeDeterminant 3) ^ a)) = 0
      rw [GroupLike.val_pow, tangentFunctional_groupLike_pow, nativeDeterminant_tangent]
      simp [Y, h₀]
    have hdiff := @differential_twist _ _ _ _ _ _ (C k) χ Y u
    simpa only [d, hχ, zero_smul, add_zero, coactComponent_apply] using hdiff
  · intro v
    let g : Matrix.GeneralLinearGroup (Fin 3) ℂ := -1
    have hdet : (p g).ofConv (χ : ℂ ⊗[ℝ] A) = (-1 : ℂ) ^ a := by
      rw [GroupLike.val_pow,map_pow,nativeDeterminant_atPoint,lemma47NativePointOfMatrix_apply]
      norm_num [g,Matrix.det_neg]
    have hscalar : atPoint (p g).ofConv (C k) = ((-1 : ℂ) ^ k) •
        (LinearMap.id : Module.End ℂ (S k)) := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (Fin 3 → ℂ))
      intro v
      rw [symmetricPowerComodule_atPoint,symmetricPowerLinearMap_tprod,
        centralNativeCompactDefining_atPoint_native,lemma47NativePointOfMatrix_apply]
      have hneg : (g.val.mulVecLin) ∘ v = fun i ↦ (-1 : ℂ) • v i :=
        funext fun i ↦ planeNegUnit_mulVec (v i)
      rw [hneg, LinearMap.smul_apply, LinearMap.id_apply]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (SymmetricPower.tprod ℂ (ι := Fin k) («M» := Fin 3 → ℂ)).map_smul_univ
          (fun _ ↦ (-1 : ℂ)) v
    rw [twist_atPoint,hdet,hscalar,LinearMap.smul_apply,LinearMap.id_apply,smul_smul]
    have hsign' : (-1 : ℂ) ^ a * (-1 : ℂ) ^ k = s₀ := by
      by_cases h : s₀ = (-1 : ℂ) ^ k
      · rw [show a = 0 from if_pos h, pow_zero, one_mul, ← h]
      · rw [show a = 1 from if_neg h, pow_one]
        rcases hsign s₀ hs₀ with h₀ | h₀ <;> rcases hsign ((-1 : ℂ) ^ k) hk with h₁ | h₁
        · exact (h (h₀.trans h₁.symm)).elim
        · rw [h₀, h₁]
          norm_num
        · rw [h₀, h₁, mul_one]
        · exact (h (h₀.trans h₁.symm)).elim
    rw [hsign']
  · intro g hg v hv
    rw [twist_atPoint]
    exact U.toSubmodule.smul_mem _ (hstab g hg v hv)

/-- The graph of a Lie equivalence between compact summands is
preserved by the entire complex orthogonal block if the two central
scalar actions agree. -/
theorem planeNativeEquiv_atOrthogonalPoint
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (c : RationalRepresentation A V) (d : RationalRepresentation A W)
    (U : Submodule ℂ V) (T : Submodule ℂ W) (F : U →ₗ[ℂ] T)
    (hU : ∀ X : compactLie, ∀ v ∈ U, originalCompactMatrixAction 3 c X.val v ∈ U)
    (hT : ∀ X : compactLie, ∀ w ∈ T, originalCompactMatrixAction 3 d X.val w ∈ T)
    (hF : ∀ (X : compactLie) (v : U),
      (F ⟨originalCompactMatrixAction 3 c X.val v,hU X v v.property⟩ : W) =
        originalCompactMatrixAction 3 d X.val (F v))
    (s₀ : ℂ)
    (hs₀ : ∀ v : U, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv c v =
      s₀ • (v : V))
    (hs₀' : ∀ w : T, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv d w =
      s₀ • (w : W))
    (g : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hg : g.val.transpose * g.val = 1) (v : U) :
    ∃ z : U, (z : V) = atPoint (p g).ofConv c v ∧
      (F z : W) = atPoint (p g).ofConv d (F v) := by
  let E := product c d
  let H : Submodule ℂ (V × W) := F.graph.map
    (LinearMap.prodMap U.subtype T.subtype)
  have hin (u : U) : ((u : V),(F u : W)) ∈ H := ⟨(u,F u),rfl,rfl⟩
  have hmem {x : V × W} (hx : x ∈ H) :
      ∃ u : U, (u : V) = x.1 ∧ (F u : W) = x.2 := by
    obtain ⟨⟨u,z⟩,h,h'⟩ := hx
    change z = F u at h
    subst z
    exact ⟨u,congrArg Prod.fst h',congrArg Prod.snd h'⟩
  have hproj (X : compactLie) (x : V × W) :
      originalCompactMatrixAction 3 E X.val x =
        (originalCompactMatrixAction 3 c X.val x.1,originalCompactMatrixAction 3 d X.val x.2) := by
    let Y := originalCompactTangentEquiv 3 ((originalNativeCompactLieEquiv 3).symm X.val)
    letI := c
    letI := d
    letI := E
    exact Prod.ext ((differential_natural Y (productFst c d) x).symm)
      ((differential_natural Y (productSnd c d) x).symm)
  have hpoint (q : Matrix.GeneralLinearGroup (Fin 3) ℂ) (x : V × W) :
      atPoint (p q).ofConv E x = (atPoint (p q).ofConv c x.1,atPoint (p q).ofConv d x.2) :=
    Prod.ext
      ((atPoint_natural (p q).ofConv (productFst c d).toLinearMap (productFst c d).map_coact x).symm)
      ((atPoint_natural (p q).ofConv (productSnd c d).toLinearMap (productSnd c d).map_coact x).symm)
  have hs := planeNativeSubspace_stable_atOrthogonalPoint E H
    (fun X x hx ↦ by
      obtain ⟨u,hu,hF'⟩ := hmem hx
      rw [hproj, ← hu, ← hF', ← hF X u]
      exact hin ⟨originalCompactMatrixAction 3 c X.val u,hU X u u.property⟩)
    g hg (.inr fun x hx ↦ by
      obtain ⟨u,hu,hF'⟩ := hmem hx
      rw [hpoint, ← hu, ← hF', hs₀, hs₀']
      exact H.smul_mem s₀ (hin u))
    ((v : V),(F v : W)) (hin v)
  rw [hpoint] at hs
  exact hmem hs

/-- The actual highest-weight submodule used for the raised plane
degree is invariant under the full orthogonal block. Its central
scalar agrees with that of the lower degree. -/
theorem planeNativeTarget_stable
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule compactLie W] [LieModule ℂ compactLie W]
    (c : RationalRepresentation A V) (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (hLie : ∀ (X : compactLie) (w : W), f ⁅X,w⁆ = originalCompactMatrixAction 3 c X.val (f w))
    (s₀ : ℂ) (hs₀ : ∀ w, atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv c (f w) =
      s₀ • f w)
    (k : ℕ) (u : W) :
    let c' := lemma47SymmetricSquare 3
    letI := c'
    letI := c
    let ct := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) (symmetricMatrices (Fin 3)) V
    let i : symmetricTracefree →ₗ[ℂ] symmetricMatrices (Fin 3) :=
      { toFun := fun X ↦ ⟨X.val, X.property.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let J := TensorProduct.map i f
    ∀ (g : Matrix.GeneralLinearGroup (Fin 3) ℂ), g.val.transpose * g.val = 1 →
      ∀ (v : targetSubmodule (k : ℂ) u),
        atPoint (p g).ofConv ct (J v.val) ∈ (targetSubmodule (k : ℂ) u).toSubmodule.map J := by
  intro c' ct i J g hg v
  letI := c'
  letI := c
  letI := ct
  let T := (targetSubmodule (k : ℂ) u).toSubmodule.map J
  have hJ (X : compactLie) (v : symmetricTracefree ⊗[ℂ] W) :
      J ⁅X,v⁆ = originalCompactMatrixAction 3 ct X.val (J v) := by
    let d := originalCompactTangentEquiv 3 ((originalNativeCompactLieEquiv 3).symm X.val)
    let sourceAction : Module.End ℂ (symmetricTracefree ⊗[ℂ] W) :=
      TensorProduct.LieModule.hasBracketAux X
    let targetAction : Module.End ℂ (symmetricMatrices (Fin 3) ⊗[ℂ] V) :=
      (LinearMap.tensorComponent (tangentFunctional _ d)).comp ct.coact
    have hsource (w : symmetricTracefree ⊗[ℂ] W) : sourceAction w = ⁅X, w⁆ := rfl
    have htarget (w : symmetricMatrices (Fin 3) ⊗[ℂ] V) :
        targetAction w = originalCompactMatrixAction 3 ct X.val w := rfl
    have h : J.comp sourceAction = targetAction.comp J := by
      apply TensorProduct.ext'
      intro Y w
      simp only [LinearMap.comp_apply, hsource, htarget]
      rw [TensorProduct.LieModule.lie_tmul_right,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul]
      have hdiff := differential_tensor d (i Y) (f w)
      change originalCompactMatrixAction 3 ct X.val (i Y ⊗ₜ[ℂ] f w) =
        originalCompactMatrixAction 3 c' X.val (i Y) ⊗ₜ[ℂ] f w +
          i Y ⊗ₜ[ℂ] originalCompactMatrixAction 3 c X.val (f w) at hdiff
      rw [show J (Y ⊗ₜ[ℂ] w) = i Y ⊗ₜ[ℂ] f w from rfl, hdiff]
      rw [hLie]
      congr 2
      · apply Subtype.ext
        change (i ⁅X,Y⁆).val = (originalCompactMatrixAction 3 c' X.val (i Y)).val
        rw [lemma47SymmetricSquare_matrixAction]
        change X.val * Y.val - Y.val * X.val = X.val * Y.val + Y.val * X.val.transpose
        rw [(LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property,Matrix.mul_neg,sub_eq_add_neg]
    simpa only [LinearMap.comp_apply, hsource, htarget] using LinearMap.congr_fun h v
  have hT (X : compactLie) (w : symmetricMatrices (Fin 3) ⊗[ℂ] V) (hw : w ∈ T) :
      originalCompactMatrixAction 3 ct X.val w ∈ T := by
    obtain ⟨z,hz,rfl⟩ := hw
    rw [← hJ]
    exact ⟨_,(targetSubmodule (k : ℂ) u).lie_mem (x := X) hz,rfl⟩
  have hcentral (w : symmetricTracefree ⊗[ℂ] W) :
      atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv ct (J w) = s₀ • J w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv,smul_add]
    | tmul Y w =>
      rw [TensorProduct.map_tmul,atPoint_tensor,hs₀,lemma47SymmetricSquare_atPoint,
        lemma47NativePointOfMatrix_apply]
      have hd : symmetricCongruence (-(1 : Matrix (Fin 3) (Fin 3) ℂ)) (i Y) = i Y := by
        apply Subtype.ext
        simp [symmetricCongruence_val]
      change symmetricCongruence (-(1 : Matrix (Fin 3) (Fin 3) ℂ)) (i Y) ⊗ₜ[ℂ] (s₀ • f w) = _
      rw [hd, TensorProduct.tmul_smul]
  have hmem (w : symmetricTracefree ⊗[ℂ] W)
      (hw : w ∈ (targetSubmodule (k : ℂ) u).toSubmodule) : J w ∈ T :=
    Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  have hneg (w : symmetricMatrices (Fin 3) ⊗[ℂ] V) (hw : w ∈ T) :
      atPoint (p (-(1 : Matrix.GeneralLinearGroup (Fin 3) ℂ))).ofConv ct w ∈ T := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    rw [hcentral]
    exact T.smul_mem s₀ (hmem x hx)
  exact planeNativeSubspace_stable_atOrthogonalPoint ct T hT g hg (.inr hneg)
    (J v.val) (hmem v.val v.property)

end ClassicalFPP.SectionFour.RealPlane
