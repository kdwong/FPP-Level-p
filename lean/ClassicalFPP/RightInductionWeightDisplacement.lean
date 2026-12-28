import ClassicalFPP.CompactLeviHighestFromFiniteSpan
import ClassicalFPP.BottomLayerResidualShift
import ClassicalFPP.CompactTypeNegativeRootWeightBasis
import ClassicalFPP.CompactLeviQuotientWeights
import ClassicalFPP.OppositeRadicalPBWWeights
import ClassicalFPP.RightCohomologicalFiniteCoefficients

noncomputable section

set_option quotPrecheck false

open CategoryTheory Module TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

private theorem transportLieWeight {V₁ : Type u} [AddCommGroup V₁] [Module ℂ V₁]
    {c d : TauCeti.Comodule ℂ B V₁} (h : c = d)
    (D₀ : AlgebraicGroupLieAlgebra ℂ B) (x : V₁) (a : ℂ)
    (hx : letI := d
          lieAction (B := B) V₁ D₀ x = a • x) :
    letI := c
    lieAction (B := B) V₁ D₀ x = a • x := by
  cases h
  exact hx

private theorem tensorLieWeight {V₁ V₂ : Type u}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [TauCeti.Comodule ℂ B V₁] [TauCeti.Comodule ℂ B V₂]
    (D₀ : AlgebraicGroupLieAlgebra ℂ B) (v : V₁) (w : V₂) {a b : ℂ}
    (hv : lieAction (B := B) V₁ D₀ v = a • v)
    (hw : lieAction (B := B) V₂ D₀ w = b • w) :
    letI := tensor ℂ B V₁ V₂
    lieAction (B := B) (V₁ ⊗[ℂ] V₂) D₀ (v ⊗ₜ[ℂ] w) = (a + b) • (v ⊗ₜ[ℂ] w) := by
  letI := tensor ℂ B V₁ V₂
  rw [lieAction_apply, differential_tensor D₀ v w]
  rw [lieAction_apply] at hv hw
  simp only [hv, hw, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "W" => relativeExteriorGKModule (H) (M) (L) (hP) (hi) hB (hinc) (hder)
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "Tₗ" T:arg => (restrictLieFunctor (H).incl (hinc) (hi)).obj (T₀ T)
local notation:max "S" n:arg T:arg => tensorProduct ((W) n) (Tₗ T) hB
local notation:max "E" m:arg => Q.oppositeRadicalPBWSubcomodule hB m
local notation:max "Z⁺" Z:arg => Q.normalizedParabolic Z
local notation "Neg" => {α : D.h.root // (α.1 D.positiveElement).re < 0}
local notation "Pos" => ↥(Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re))

local instance : TauCeti.Comodule ℂ B (UniversalEnvelopingAlgebra ℂ Q.oppositeRadical) :=
  Q.oppositeRadicalEnvelopingCoaction

/-- The root lists and exterior subsets giving a displacement between an
ambient compact weight and a weight of the inducing Levi module. -/
structure RightInductionRootDisplacement where
  compactLowering : List Neg
  oppositePBW : List Q.RadicalRoot
  omittedExterior : Finset Pos
  negativeExterior : Finset Pos

/-- The contribution of the compact lowering, opposite radical word,
and the two exterior subsets to the ambient highest weight. -/
def RightInductionRootDisplacement.weight (b : C.RightInductionRootDisplacement) : C.Weight :=
  -((b.compactLowering.map fun α ↦ α.val.1.toLinear).sum) +
    (b.oppositePBW.map fun α ↦ C.root α.val).sum +
    (∑ α ∈ b.omittedExterior, α.val.1.toLinear) +
    (∑ α ∈ b.negativeExterior, α.val.1.toLinear)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 7500 in
set_option backward.isDefEq.respectTransparency false in
/-- Every occurring ambient compact highest weight differs from an
inducing compact Levi highest weight by the determinant shift and a sum of roots
from the finite relative-cohomology coefficient. -/
theorem exists_rightInduction_highestWeight_displacement_with_degree
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    letI := Z.coaction
    ∃ (b : C.RightInductionRootDisplacement) (z : Z.V), z ≠ 0 ∧
      n + b.omittedExterior.card = Q.degree + b.negativeExterior.card ∧
      (∀ A : D.h, lieAction (B := B) Z.V (C.tangent A) z =
        (η - C.noncompactShift - b.weight) A • z) ∧
      ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
        Q.ambientPair.inclusion Y ∈
          (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
        lieAction (B := B) Z.V Y z = 0 := by
  classical
  let _ := Z.coaction
  let _ := (Z⁺ Z).coaction
  let _ := (S n T).coaction
  let _ := ((W) n).coaction
  let _ := (Tₗ T).coaction
  obtain ⟨m, φ, x, y, hφ⟩ := Q.exists_finite_coefficient_of_rightCohomologicalInduction
    hC hB T Z C.ambient_isLinearlyReductive C.levi_isLinearlyReductive n f hf
  let _ := (E m).instComodule
  let _ := tensor ℂ B (E m) (S n T).V
  obtain ⟨IE, e, pe, he⟩ := C.exists_oppositeRadicalPBW_weightBasis m
  obtain ⟨IW, w, om, ng, hd, hw⟩ := C.exists_compactLeviQuotientExterior_weightBasis_with_degree n
  obtain ⟨IT, c₀, lc, hc⟩ := C.exists_compactType_negativeRootWeightBasis T hT η v hv hcart hpos
  let b := e.tensorProduct (w.tensorProduct c₀)
  have hb (i : IE) (j : IW) (k : IT) : b (i, j, k) = e i ⊗ₜ[ℂ] (w j ⊗ₜ[ℂ] c₀ k) := by
    rw [Basis.tensorProduct_apply', Basis.tensorProduct_apply']
  have hn : ∃ i j k, φ (e i ⊗ₜ[ℂ] (w j ⊗ₜ[ℂ] c₀ k)) ≠ 0 := by
    by_contra! h
    have hz : φ.toLinearMap = 0 := by
      apply b.ext
      rintro ⟨i, j, k⟩
      rw [hb, LinearMap.zero_apply]
      exact h i j k
    exact hφ (LinearMap.congr_fun hz _)
  let defect (i : IE × IW × IT) : C.RightInductionRootDisplacement :=
    ⟨lc i.2.2, pe i.1, om i.2.1, ng i.2.1⟩
  let wt (i : IE × IW × IT) : C.Weight := η - C.noncompactShift - (defect i).weight
  let z (i : IE × IW × IT) : Z.V := φ (b i)
  have hN (Y : AlgebraicGroupLieAlgebra ℂ B) (x : Z.V) :
      lieAction (B := B) (Z⁺ Z).V Y x =
        lieAction (B := B) Z.V Y x + Q.determinantTrace (Q.leviPair.inclusion Y) • x := by
    change coactComponent (tangentFunctional B Y) («M» := (Z⁺ Z).V) x = _
    rw [← LinearMap.congr_fun ((Z⁺ Z).differential Y)]
    have hinc₀ : Q.parabolicPair.inclusion Y =
        LieSubalgebra.inclusion Q.levi_le_parabolic (Q.leviPair.inclusion Y) := by
      apply Subtype.ext
      exact DFunLike.congr_fun (Q.parabolic_inclusion.trans Q.levi_inclusion.symm) Y
    rw [hinc₀]
    change (Q.normalizedLevi Z).action (Q.projection (LieSubalgebra.inclusion Q.levi_le_parabolic
      (Q.leviPair.inclusion Y))) x = _
    rw [Q.projection_levis]
    change Q.leviDeterminantTwist Z.action (Q.leviPair.inclusion Y) x = _
    rw [Q.leviDeterminantTwist_apply, LinearMap.congr_fun (Z.differential Y)]
    rfl
  have hweight (p : IE × IW × IT) (A : D.h) :
      lieAction (B := B) Z.V (C.tangent A) (z p) = wt p A • z p := by
    rcases p with ⟨i, j, k⟩
    let u := e i ⊗ₜ[ℂ] (w j ⊗ₜ[ℂ] c₀ k)
    let x : Z.V := φ u
    let a : C.RightInductionRootDisplacement := defect (i, j, k)
    change lieAction (B := B) Z.V (C.tangent A) (φ (b (i, j, k))) =
      (η - C.noncompactShift - a.weight) A • φ (b (i, j, k))
    rw [hb]
    change lieAction (B := B) Z.V (C.tangent A) x =
      (η - C.noncompactShift - a.weight) A • x

    let D₀ := C.tangent A
    have hAT : (M).inclusion D₀ = (A : P.k) := by
      apply Subtype.ext
      exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D₀).trans
        ((DFunLike.congr_fun Q.levi_inclusion D₀).symm.trans (C.tangent_eq A))
    have hAD : (H).incl ((L).inclusion D₀) = (A : P.k) :=
      (DFunLike.congr_fun (hinc) D₀).trans hAT
    have hA : lieAction (B := B) (Tₗ T).V D₀ (c₀ k) =
        (η + ((lc k).map fun α ↦ α.val.1.toLinear).sum) A • c₀ k := by
      rw [lieAction_apply, ← LinearMap.congr_fun ((Tₗ T).differential D₀)]
      change T.action ((H).incl ((L).inclusion D₀)) (c₀ k) = _
      exact (congrArg (fun Y : P.k ↦ T.action Y (c₀ k)) hAD).trans (hc k A)
    have hAW : lieAction (B := B) ((W) n).V D₀ (w j) =
        (Q.compactRadicalTrace hC hB D₀ - (∑ α ∈ om j, α.val.1 A) -
          (∑ α ∈ ng j, α.val.1 A)) • w j :=
      transportLieWeight (relativeExterior_coaction (H) (M) (L) (hP) (hi) hB (hinc) (hder) n)
        D₀ (w j) _ (hw j A)
    have hE : lieAction (B := B) (E m) D₀ (e i) =
        -(((pe i).map fun α ↦ C.root α.val).sum A) • e i := (he i).2 A
    have hu : lieAction (B := B) (E m ⊗[ℂ] (S n T).V) D₀ u =
        (η A + Q.compactRadicalTrace hC hB D₀ - (RightInductionRootDisplacement.weight C a) A) • u := by
      let w₀ : ((W) n).V := w j
      let v₀ : (Tₗ T).V := c₀ k
      let y : (S n T).V := w₀ ⊗ₜ[ℂ] v₀
      have hy := transportLieWeight (tensorProduct_coaction ((W) n) (Tₗ T) hB)
        D₀ y _ (tensorLieWeight (V₁ := ((W) n).V) (V₂ := (Tₗ T).V) D₀ w₀ v₀ hAW hA)
      have ht := tensorLieWeight (V₁ := E m) (V₂ := (S n T).V) D₀ (e i) y hE hy
      refine ht.trans (congrArg (fun c : ℂ ↦ c • (e i ⊗ₜ[ℂ] y)) ?_)
      simp only [a, defect, RightInductionRootDisplacement.weight, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.sum_apply, LieModule.Weight.toLinear_apply]
      abel
    have hn := differential_natural D₀ φ u
    change lieAction (B := B) (Z⁺ Z).V D₀ x =
      φ (lieAction (B := B) (E m ⊗[ℂ] (S n T).V) D₀ u) at hn
    rw [hu, map_smul] at hn
    have htrace : Q.determinantTrace (Q.leviPair.inclusion D₀) =
        Q.compactRadicalTrace hC hB D₀ + C.noncompactShift A :=
      (Q.determinantTrace_eq_compactRadicalTrace_add hC hB D₀).trans rfl
    rw [hN D₀ x, htrace] at hn
    let t := Q.compactRadicalTrace hC hB D₀
    apply add_right_cancel (b := (t + C.noncompactShift A) • x)
    calc
      _ = (η A + t - (RightInductionRootDisplacement.weight C a) A) • x := hn
      _ = _ := by
        rw [← add_smul]
        congr 1
        simp only [LinearMap.sub_apply]
        abel


  letI : FiniteDimensional ℂ (E m) := Q.oppositeRadicalPBWSubcomodule_finite hB m
  letI : FiniteDimensional ℂ ((W) n).V := by
    change FiniteDimensional ℂ (⋀[ℂ]^n (P.k ⧸ (H).toSubmodule))
    exact Module.Finite.of_basis ((Module.finBasis ℂ _).exteriorPower n)
  letI : FiniteDimensional ℂ (Tₗ T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  letI : FiniteDimensional ℂ (S n T).V :=
    inferInstanceAs (FiniteDimensional ℂ (((W) n).V ⊗[ℂ] (Tₗ T).V))
  letI : Finite (IE × IW × IT) := Module.Finite.finite_basis b
  let j := (M).inclusion
  let eₗ : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ Q.l.comap P.k.incl :=
    (LieEquiv.ofInjective j C.compactInclusion_injective).trans (Q.compactLeviTangentLieEquiv hC)
  let d := (lieAction (B := B) Z.V).comp eₗ.symm.toLieHom
  have hCartan (A : D.h) : eₗ (C.tangent A) = C.compactCartanIntoLevi A := by
    apply Subtype.ext
    apply Subtype.ext
    change ((j (C.tangent A) : P.k) : ℂ ⊗[ℝ] g₀) = ((A : P.k) : ℂ ⊗[ℝ] g₀)
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) _).trans
      ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq A))
  have hspan : Submodule.span ℂ (Set.range z) = LinearMap.range φ.toLinearMap := by
    let f := φ.toLinearMap
    have hrange : Set.range z = f '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    calc
      Submodule.span ℂ (Set.range z) = Submodule.span ℂ (f '' Set.range b) :=
        congrArg (Submodule.span ℂ) hrange
      _ = Submodule.map f (Submodule.span ℂ (Set.range b)) :=
        (Submodule.map_span f (Set.range b)).symm
      _ = LinearMap.range φ.toLinearMap := by
        rw [b.span_eq, Submodule.map_top]
  have hstable (Y : Q.l.comap P.k.incl) (u : Z.V)
      (hu : u ∈ Submodule.span ℂ (Set.range z)) :
      d Y u ∈ Submodule.span ℂ (Set.range z) := by
    rw [hspan] at hu ⊢
    obtain ⟨v, rfl⟩ := hu
    let y := eₗ.symm Y
    have hf' := differential_natural y φ v
    change lieAction (B := B) (Z⁺ Z).V y (φ v) =
      φ (lieAction (B := B) (E m ⊗[ℂ] (S n T).V) y v) at hf'
    have he : d Y (φ v) =
        φ (lieAction (B := B) (E m ⊗[ℂ] (S n T).V) y v -
          Q.determinantTrace (Q.leviPair.inclusion y) • v) := by
      rw [map_sub, map_smul, ← hf', hN]
      change d Y (φ v) = d Y (φ v) + _ - _
      exact (add_sub_cancel_right _ _).symm
    exact ⟨_, he.symm⟩
  obtain ⟨p, hp, hpos'⟩ := C.exists_leviHighest_of_finite_stable_span d z wt
    (fun p A ↦ by
      change lieAction (B := B) Z.V (eₗ.symm (C.compactCartanIntoLevi A)) (z p) = _
      rw [← hCartan, eₗ.symm_apply_apply]
      exact hweight p A)
    (by
      obtain ⟨i, j, k, hijk⟩ := hn
      exact ⟨(i, j, k), by simpa only [z, hb] using hijk⟩) hstable
  refine ⟨defect p, z p, hp, hd p.2.1, hweight p, ?_⟩
  intro y hy
  have hposₗ : eₗ y ∈
      (positiveRootSubalgebra D.h D.positiveElement).comap (Q.l.comap P.k.incl).incl := by
    change j y ∈ positiveRootSubalgebra D.h D.positiveElement
    obtain ⟨a, ha, hea⟩ := hy
    have eq : (a : P.k) = j y := Subtype.val_injective
      (hea.trans (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) y).symm)
    exact eq ▸ ha
  have hzero := hpos' ⟨eₗ y, hposₗ⟩
  change lieAction (B := B) Z.V (eₗ.symm (eₗ y)) (z p) = 0 at hzero
  simpa only [eₗ.symm_apply_apply] using hzero

/-- An occurring highest weight gives the indicated inducing compact
highest vector and its root displacement. -/
theorem exists_rightInduction_highestWeight_displacement
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    letI := Z.coaction
    ∃ (b : C.RightInductionRootDisplacement) (z : Z.V), z ≠ 0 ∧
      (∀ A : D.h, lieAction (B := B) Z.V (C.tangent A) z =
        (η - C.noncompactShift - b.weight) A • z) ∧
      ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
        Q.ambientPair.inclusion Y ∈
          (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
        lieAction (B := B) Z.V Y z = 0 := by
  obtain ⟨b, z, hz, _, hcartZ, hposZ⟩ :=
    C.exists_rightInduction_highestWeight_displacement_with_degree Z n T hT η v hv hcart hpos f hf
  exact ⟨b, z, hz, hcartZ, hposZ⟩

/-- The inducing highest vector in the preceding comparison also gives
a nonzero vector of the specified joint Cartan weight. -/
theorem exists_rightInduction_weight_displacement
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    letI := Z.coaction
    ∃ (b : C.RightInductionRootDisplacement) (z : Z.V), z ≠ 0 ∧
      ∀ A : D.h, lieAction (B := B) Z.V (C.tangent A) z =
        (η - C.noncompactShift - b.weight) A • z := by
  obtain ⟨b, z, hz, hweight, _⟩ :=
    C.exists_rightInduction_highestWeight_displacement Z n T hT η v hv hcart hpos f hf
  exact ⟨b, z, hz, hweight⟩

end ClassicalFPP.BottomLayerCartan
