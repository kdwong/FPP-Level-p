import ClassicalFPP.SectionFiveQuaternionicOrdinaryHighestLine
import ClassicalFPP.PairTensorFactorAction

/-! The actual inducing character space is a line, by the Section 4 tensor argument. -/

noncomputable section
open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

section
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

private theorem prescribed_lines_dim {r : ℕ} (X : Fin r → Representations.{u} P)
    (Y : Representations.{u} P) (v : ∀ i, (X i).V) (hv : ∀ i, v i ≠ 0)
    (T : Fin r → Type) (p : ∀ i, T i → B →ₐ[ℂ] ℂ) (a : ∀ i, T i → ℂ)
    (hX : ∀ i (z : T i) l, l ≠ i → atPoint (p i z) (X l).coaction = LinearMap.id)
    (hY : ∀ i (z : T i), atPoint (p i z) Y.coaction = LinearMap.id)
    (hline : ∀ i {W : Type u} [AddCommGroup W] [Module ℂ W] (x : (X i).V ⊗[ℂ] W),
      (∀ z : T i, TensorProduct.map (atPoint (p i z) (X i).coaction) LinearMap.id x = a i z • x) →
      ∃ y : W, x = v i ⊗ₜ[ℂ] y)
    (Z : Representations.{u} P) (hZ : Z = (List.ofFn X).foldr Representations.rationalTensorProduct Y)
    (L : Submodule ℂ Z.V) [FiniteDimensional ℂ Z.V] [FiniteDimensional ℂ Y.V]
    (hy : Module.finrank ℂ Y.V = 1)
    (h : ∀ x ∈ L, ∀ i (z : T i), atPoint (p i z) Z.coaction x = a i z • x) :
    Module.finrank ℂ L ≤ 1 := by
  subst Z
  obtain ⟨f, _, _, hsupp⟩ := pairTensorFold_prescribedLines X Y v hv T p a hX hY hline
  have hle : L ≤ LinearMap.range f := by
    intro x hx
    obtain ⟨y, hy⟩ := hsupp x (h x hx)
    exact ⟨y, hy.symm⟩
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le f).trans_eq hy)

end

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (lam : Fin s → ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "X" => fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance : FiniteDimensional ℂ (Z).V := quaternionicResidualOrdinarySymmetricCoefficient_finite s m lam

/-- The simultaneous character space for the prescribed full complex
diagonal torus, including the independent residual torus. -/
def quaternionicResidualOrdinaryHighestSpace : Submodule ℂ (Z).V :=
  ⨅ z : Fin s → ℂˣ, ⨅ w : Fin m → ℂˣ,
    Module.End.eigenspace
      (atPoint (quaternionicResidualOrdinaryDiagonalPoint s m z w) (Z).coaction)
      (∏ i, (z i : ℂ) ^ lam i)

private theorem axis_other_factor (i j : Fin s) (z : ℂˣ) (hji : j ≠ i) :
    atPoint (quaternionicResidualOrdinaryAxisPoint s m i z) (X j).coaction = LinearMap.id := by
  let E := quaternionicResidualOrdinarySymmetricLineCoordinates s m j (lam j)
  apply LinearMap.ext
  intro v
  apply E.injective
  have h := quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct s m
    (fun l ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ if l = i then z else 1), symplecticDiagonalMatrix_mem _⟩,
      ⟨symplecticDiagonalMatrix (fun _ : Fin m ↦ 1), symplecticDiagonalMatrix_mem _⟩) j (lam j) v
  have hpair : symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ (1 : ℂˣ))) =
      LinearMap.id := by
    ext u <;> simp [symplecticLinePairAction, symplecticDiagonalMatrix]
  have hmap : symmetricPowerLinearMap (LinearMap.id : Module.End ℂ (ℂ × ℂ)) (lam j) = LinearMap.id := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin (lam j)) (ℂ × ℂ))
    intro u
    simp only [symmetricPowerLinearMap_tprod, LinearMap.id_apply]
    rfl
  simpa only [E, quaternionicResidualOrdinaryAxisPoint, quaternionicResidualOrdinaryDiagonalPoint,
    if_neg hji, ite_false, hpair, hmap, LinearMap.id_apply] using h

private theorem prescribed_finrank_le :
    Module.finrank ℂ (quaternionicResidualOrdinaryHighestSpace s m lam) ≤ 1 := by
  let Y := Representations.trivialCoefficients M (ModuleCat.of ℂ ℂ)
  letI : FiniteDimensional ℂ Y.V := (inferInstance : FiniteDimensional ℂ ℂ)
  let v := fun i ↦ quaternionicResidualOrdinarySymmetricLineHighest s m i (lam i)
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  let p : ∀ _ : Fin s, PUnit → B →ₐ[ℂ] ℂ := fun i _ ↦ quaternionicResidualOrdinaryAxisPoint s m i two
  refine prescribed_lines_dim (P := M) (X) Y v
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineHighest_ne_zero s m i (lam i))
    (fun _ ↦ PUnit) p (fun i _ ↦ (2 : ℂ) ^ lam i)
    (fun i _ j hji ↦ axis_other_factor s m lam i j two hji)
    (fun i _ ↦ LinearMap.ext (fun a ↦ Representations.trivialCoefficients_atPoint M (p i PUnit.unit) _ a))
    (fun i {W₀} _ _ t ht ↦ quaternionicResidualOrdinarySymmetricLine_axis_tensor s m i (lam i) t (ht PUnit.unit))
    (Z) rfl (quaternionicResidualOrdinaryHighestSpace s m lam) (Module.finrank_self ℂ) ?_
  intro a ha i _
  have he := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp ha
    (fun j ↦ if j = i then two else 1)) (fun _ ↦ 1)
  have hp : (∏ j : Fin s, (↑(if j = i then two else 1) : ℂ) ^ lam j) = (2 : ℂ) ^ lam i := by
    rw [Finset.prod_eq_single i]
    · simp [two]
    · intro j _ hji
      simp [hji]
    · simp
  exact (Module.End.mem_eigenspace_iff.mp he).trans (congrArg (fun c : ℂ ↦ c • a) hp)

/-- The prescribed character occurs in the actual inducing coefficient
with multiplicity one, in every rank and every symmetric degree. -/
theorem quaternionicResidualOrdinaryHighestSpace_finrank :
    Module.finrank ℂ (quaternionicResidualOrdinaryHighestSpace s m lam) = 1 := by
  have hdim := prescribed_finrank_le s m lam
  let L := quaternionicResidualOrdinaryHighestSpace s m lam
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let h := C.symm (quaternionicResidualCoefficientHighest lam)
  have hmem : h ∈ L := by
    apply (Submodule.mem_iInf _).mpr
    intro z
    apply (Submodule.mem_iInf _).mpr
    intro w
    exact Module.End.mem_eigenspace_iff.mpr (quaternionicResidualOrdinaryHighest_diagonal s m lam z w)
  have hn : h ≠ 0 := by
    intro he
    apply quaternionicResidualCoefficientHighest_ne_zero lam
    exact (C.apply_symm_apply _).symm.trans ((congrArg C he).trans (map_zero C))
  letI : Nontrivial L := ⟨⟨⟨h, hmem⟩, 0, fun he ↦ hn (congrArg Subtype.val he)⟩⟩
  have hpos : 0 < Module.finrank ℂ L := Module.finrank_pos
  change Module.finrank ℂ L = 1
  exact Nat.le_antisymm hdim (Nat.succ_le_iff.mpr hpos)

end ClassicalFPP.SectionFive
