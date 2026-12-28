import ClassicalFPP.RightInductionWeightDisplacement
import ClassicalFPP.ParabolicLeviDerivedCharacter
import ClassicalFPP.BottomLayerGradingScalar

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

private theorem real_list_sum_apply {I : Type*} (a : I → C.Weight) (l : List I) (H : D.h) :
    ((l.map a).sum H).re = (l.map fun i ↦ (a i H).re).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, Complex.add_re, ih]

private theorem real_list_sum_nonneg {I : Type*} (a : I → ℝ) (l : List I)
    (ha : ∀ i ∈ l, 0 ≤ a i) : 0 ≤ (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (ha i (by simp)) (ih (fun i hi ↦ ha i (List.mem_cons_of_mem _ hi)))

/-- The exterior contribution to the displacement is a lower bound
whenever the compact lowering and opposite radical terms have the
indicated signs. -/
theorem RightInductionRootDisplacement.exterior_re_le
    (b : C.RightInductionRootDisplacement) (H : D.h)
    (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 H).re ≤ 0)
    (hrad : ∀ α : Q.RadicalRoot, 0 ≤ (C.root α.val H).re) :
    (∑ α ∈ b.omittedExterior, (α.val.1 H).re) +
      (∑ α ∈ b.negativeExterior, (α.val.1 H).re) ≤ ((RightInductionRootDisplacement.weight C b) H).re := by
  have h₁ : (((b.compactLowering.map fun α ↦ α.val.1.toLinear).sum H)).re ≤ 0 := by
    rw [C.real_list_sum_apply]
    generalize b.compactLowering = l
    induction l with
    | nil => simp
    | cons α l ih =>
      exact add_nonpos (hneg α.val α.property) ih
  have h₂ : 0 ≤ (((b.oppositePBW.map fun α ↦ C.root α.val).sum H)).re := by
    rw [C.real_list_sum_apply]
    exact real_list_sum_nonneg _ _ (fun α _ ↦ hrad α)
  simp only [RightInductionRootDisplacement.weight, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, Complex.add_re, Complex.neg_re,
    Complex.re_sum, LieModule.Weight.toLinear_apply]
  linarith

/-- The displacement from the finite relative cohomology coefficient
is nonnegative on any compact Cartan direction nonnegative on the
radical and on the compact positive roots. -/
theorem RightInductionRootDisplacement.re_nonnegative
    (b : C.RightInductionRootDisplacement) (H : D.h)
    (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 H).re ≤ 0)
    (hcomp : ∀ α : D.h.root, 0 < (α.1 C.compactGrading).re → 0 ≤ (α.1 H).re)
    (hrad : ∀ α : Q.RadicalRoot, 0 ≤ (C.root α.val H).re) :
    0 ≤ ((RightInductionRootDisplacement.weight C b) H).re := by
  apply le_trans _ (RightInductionRootDisplacement.exterior_re_le C b H hneg hrad)
  exact add_nonneg
    (Finset.sum_nonneg fun α _ ↦ hcomp α.val (Finset.mem_filter.mp α.property).2)
    (Finset.sum_nonneg fun α _ ↦ hcomp α.val (Finset.mem_filter.mp α.property).2)

/-- The root displacement gives the difference from the shifted
prescribed compact weight on every Cartan direction central in the
Levi. In particular the same displacement works simultaneously on
all such directions. -/
theorem exists_rightInduction_leviCenter_displacement_with_degree
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (n : ℕ) (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ∃ b : C.RightInductionRootDisplacement,
      n + b.omittedExterior.card = Q.degree + b.negativeExterior.card ∧
      ∀ H : D.h, (j (C.includeCompact H)) ∈ Q.leviCenter →
        (η - (ξ + C.noncompactShift)) H = (RightInductionRootDisplacement.weight C b) H := by
  let _ := Z.coaction
  obtain ⟨b, z, hz, hd, he, _⟩ :=
    C.exists_rightInduction_highestWeight_displacement_with_degree Z n T hT η v hv hcart hpos f hf
  obtain ⟨u, hu, hξ⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hτ hτocc
  refine ⟨b, hd, fun H hH ↦ ?_⟩
  let a : Q.leviCenter := ⟨j (C.includeCompact H), hH⟩
  let s := param (Q.leviCenterCartanInclusion a)
  have hs := (Q.hasLeviInfinitesimalCharacter_restrictions Z param hχ).2 a
  have hcoeff (c : ℂ) (w : Z.V) (hw : w ≠ 0)
      (hw' : Z.action (a : Q.l) w = c • w) : c = s := by
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp ?_).resolve_right hw
    rw [sub_smul, ← hw', hs w, sub_self]
  have h₁ := hcoeff (ξ H) u hu (hξ H)
  have ht : Q.leviPair.inclusion (C.tangent H) = (a : Q.l) :=
    Subtype.ext ((C.tangent_eq H).trans (C.include_eq H).symm)
  have h₂ : (η - C.noncompactShift - (RightInductionRootDisplacement.weight C b)) H = s := by
    apply hcoeff _ z hz
    rw [← ht, LinearMap.congr_fun (Z.differential (C.tangent H))]
    exact he H
  simp only [LinearMap.sub_apply, LinearMap.add_apply] at h₂ ⊢
  rw [h₁]
  linear_combination h₂

/-- On the Levi centre the same root displacement works in every direction. -/
theorem exists_rightInduction_leviCenter_displacement
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (n : ℕ) (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ∃ b : C.RightInductionRootDisplacement,
      ∀ H : D.h, (j (C.includeCompact H)) ∈ Q.leviCenter →
        (η - (ξ + C.noncompactShift)) H = (RightInductionRootDisplacement.weight C b) H := by
  obtain ⟨b, _, hb⟩ := C.exists_rightInduction_leviCenter_displacement_with_degree
    Z param hχ τ ξ hτ hτocc n T hT η v hv hcart hpos f hf
  exact ⟨b, hb⟩

end ClassicalFPP.BottomLayerCartan
