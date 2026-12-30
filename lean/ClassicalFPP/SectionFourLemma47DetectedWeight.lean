import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47DiagonalProductPoint
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight
import ClassicalFPP.SectionFourLemma47LineInducingWeight

/-! The compatibility conditions on a diagonal weight detected by a compact intertwiner. -/

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "ρ" => lemma47SplitCompactComplexRestriction w
local notation "probe" => (lemma47SplitDiagonalProductPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "frame" => (lemma47CompactIsotropicFrame (n := n) (m := m) (R := R) (j := j) (b := b) e)

include e d hd he in
/-- A compact intertwiner sends a translated weight vector to the
simultaneous eigenspace for its restricted diagonal character. -/
theorem lemma47SplitDiagonalProductPoint_intertwiner_at {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (c : RationalRepresentation A₀ V) (Z : TauCeti.Comodule ℂ B U)
    (β : Fin n → ℤ) (v : V) (h : ∀ i,
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (f : V →ₗ[ℂ] U)
    (hf : let v₀ := atPoint (lemma47NativePointOfMatrix n frame).ofConv c v
      ∀ (p : B →ₐ[ℂ] ℂ), f (atPoint (p.comp (ρ).toAlgHom) c v₀) = atPoint p Z (f v₀))
    (z : Fin m → ℂˣ) (x : Fin R → ℂˣ) (s : Fin j ⊕ Fin b → ℂˣ) (hs : ∀ i, (s i : ℂ) ^ 2 = 1) :
    let p := probe z x s hs
    let y := f (atPoint (lemma47NativePointOfMatrix n frame).ofConv c v)
    let rowWeight := lemma47ProductWeight e β
    atPoint p Z y = ((∏ i, (((z i) ^ rowWeight.holomorphic i : ℂˣ) : ℂ)) *
        ((∏ i, (((x i) ^ (rowWeight.upper i - rowWeight.lower i) : ℂˣ) : ℂ)) *
          ((∏ i, (((s (.inl i)) ^ rowWeight.signLine i : ℂˣ) : ℂ)) *
            ∏ i, (((s (.inr i)) ^ rowWeight.trivialLine i : ℂˣ) : ℂ)))) • y := by
  dsimp only
  let p := probe z x s hs
  let X := lemma47NativePointOfMatrix n frame
  have hmat := lemma47SplitDiagonalProductPoint_matrix (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he z x s hs
  have hp := lemma47OriginalDiagonalWeight_inFrame n c β v h frame (toConv (p.comp (ρ).toAlgHom))
    (lemma47DiagonalProductValues z x s ∘ e.symm) hmat
  have hchar := lemma47DiagonalProduct_character e β z x s
  rw [← hf p, hp, map_smul]
  exact congrArg (fun a : ℂ ↦ a • f (atPoint X.ofConv c v)) hchar

include e d hd he in
/-- Every ordered diagonal weight detected by an intertwiner into the
actual enlarged inducing coefficient satisfies all its compatibility
conditions. -/
theorem lemma47_detected_weight_compatible_at {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : ℕ) (hA : 0 < A)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible)
    (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u = ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (c : RationalRepresentation A₀ V) (β : Fin n → ℤ) (v : V)
    (h : ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (f : V →ₗ[ℂ] (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).V)
    (hf : let v₀ := atPoint (lemma47NativePointOfMatrix n frame).ofConv c v
      ∀ (p : B →ₐ[ℂ] ℂ), f (atPoint (p.comp (ρ).toAlgHom) c v₀) =
        atPoint p (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).coaction (f v₀))
    (hv : f (atPoint (lemma47NativePointOfMatrix n frame).ofConv c v) ≠ 0)
    (horder : ∀ i, (lemma47ProductWeight e β).lower i ≤ (lemma47ProductWeight e β).upper i) :
    (lemma47ProductWeight e β).Compatible (A : ℤ) k := by
  let rowWeight := lemma47ProductWeight e β
  let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
  let y := f (atPoint (lemma47NativePointOfMatrix n frame).ofConv c v)
  have heigen := lemma47SplitDiagonalProductPoint_intertwiner_at (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he c Z.coaction β v h f hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply lemma47SplitInducingCoefficient_plane_degree e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) i
      (rowWeight.upper i - rowWeight.lower i) (sub_nonneg.mpr (horder i)) y hv
    intro z
    have hpoint := heigen (fun _ ↦ 1) (fun l ↦ if l = i then z else 1) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
    dsimp only at hpoint
    simp only [_root_.one_zpow, Units.val_one, Finset.prod_const_one, mul_one, one_mul] at hpoint
    rw [Finset.prod_eq_single i] at hpoint
    · simp only [if_pos rfl, ite_true] at hpoint
      exact hpoint
    · intro l _ hl
      simp [hl]
    · simp
  · intro i
    have hpoint := heigen (fun _ ↦ 1) (fun _ ↦ 1) (lemma47LineSignUnits (.inl i))
      (lemma47LineSignUnits_square (.inl i))
    dsimp only at hpoint
    simp only [_root_.one_zpow, Units.val_one, Finset.prod_const_one, one_mul, lemma47LineSignUnits,
      Sum.inr_ne_inl, if_false, mul_one] at hpoint
    rw [Finset.prod_eq_single i] at hpoint
    · simp only [ite_true] at hpoint
      exact lemma47SplitInducingCoefficient_line_parity e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) (.inl i) (rowWeight.signLine i) y hv hpoint
    · intro l _ hl
      simp [hl]
    · simp
  · intro i
    have hpoint := heigen (fun _ ↦ 1) (fun _ ↦ 1) (lemma47LineSignUnits (.inr i))
      (lemma47LineSignUnits_square (.inr i))
    dsimp only at hpoint
    simp only [_root_.one_zpow, Units.val_one, Finset.prod_const_one, one_mul, lemma47LineSignUnits,
      Sum.inl_ne_inr, if_false] at hpoint
    rw [Finset.prod_eq_single i] at hpoint
    · simp only [ite_true] at hpoint
      have hpar := lemma47SplitInducingCoefficient_line_parity e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
        (.inr i) (rowWeight.trivialLine i) y hv hpoint
      obtain ⟨r, hr⟩ := hpar
      change rowWeight.trivialLine i = ((A - 1 : ℕ) : ℤ) + 2 * r at hr
      rw [Nat.cast_sub (Nat.succ_le_iff.mpr hA), Nat.cast_one] at hr
      exact ⟨r, hr⟩
    · intro l _ hl
      simp [hl]
    · simp
  · apply lemma47SplitInducingCoefficient_holomorphic_weight e d hd he A k hk Y hY u hu hscalar hlower
      rowWeight.holomorphic y hv
    intro z
    have hpoint := heigen z (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_pow 2)
    simp only [_root_.one_zpow, Units.val_one, Finset.prod_const_one, mul_one] at hpoint
    exact hpoint

include e d hd he in
theorem lemma47_detected_weight_compatible {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : ℕ) (hA : 0 < A)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible)
    (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u = ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (c : RationalRepresentation A₀ V) (β : Fin n → ℤ) (v : V)
    (h : ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (f : V →ₗ[ℂ] (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).V)
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) v, f (atPoint (p.comp (ρ).toAlgHom) c v) =
      atPoint p (indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)).coaction (f v))
    (hv : f (atPoint (lemma47NativePointOfMatrix n frame).ofConv c v) ≠ 0)
    (horder : ∀ i, (lemma47ProductWeight e β).lower i ≤ (lemma47ProductWeight e β).upper i) :
    (lemma47ProductWeight e β).Compatible (A : ℤ) k :=
  lemma47_detected_weight_compatible_at e d hd he A hA k hk Y hY u hu hscalar hlower c β v h f
    (fun p ↦ hf p _) hv horder

end ClassicalFPP.SectionFour
