import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47InducingTensorLines
import ClassicalFPP.SectionFourLemma47Multiplicity
import ClassicalFPP.PointRepresentation

/-! The distinguished eigenspace of the actual inducing coefficient. -/

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Rot" => Lemma47CompactRotationProduct R j b m

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "Levi" => lemma47SplitLeviPair w
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "p" => (lemma47SplitRotationPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "pprobe" => (lemma47PlaneDiagonalProbe (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "res" => (lemma47SplitResidualModule (n := n) (m := m) (Z := Fin m) (J := J₀)
  I₀ e d hd he (Equiv.refl (Fin m)))
local notation "lines" => (fun {a : ℕ} (A : ℕ) (f : Fin a → Fin j ⊕ Fin b) (T : Representations Levi) ↦
  (List.ofFn (fun i ↦ line A (f i))).foldr Representations.rationalTensorProduct T)
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))

private def planeRotationProbe (i : Fin R) (z : ℂˣ) : Rot :=
  (fun l ↦ planeComplexDiagonalEquiv (if l = i then z else 1), (1, 1))

private theorem planeRotationProbe_parameter (i l : Fin R) (z : ℂˣ) :
    lemma47RotationParameter (planeRotationProbe (j := j) (b := b) (m := m) i z) l =
      if l = i then z else 1 := MulEquiv.symm_apply_apply _ _

include e d hd he in
private theorem planeRotationProbe_point (i : Fin R) (z : ℂˣ) :
    (p (planeRotationProbe i z)).ofConv = pprobe i z := by
  rw [lemma47SplitRotationPoint_apply]
  simp only [planeRotationProbe_parameter, lemma47PlaneDiagonalProbe, lemma47NativeDiagonalPoint_one]
  rfl

private theorem planeRotationProbe_character (A : ℕ) (k : Fin R → ℕ) (i : Fin R) (z : ℂˣ) :
    (χ A k (planeRotationProbe i z) : ℂ) = (z : ℂ) ^ k i := by
  rw [lemma47LowestCompactCharacter_apply]
  have hS (l : Fin j ⊕ Fin b) :
      (lemma47RotationSign (planeRotationProbe (j := j) (b := b) (m := m) i z) l : ℂ) = 1 := rfl
  have hN : (originalNativeSymplecticMatrixCoordinates m).points
      (planeRotationProbe (j := j) (b := b) (m := m) i z).2.2 = 1 :=
    map_one ((originalNativeSymplecticMatrixCoordinates m).points)
  simp only [planeRotationProbe_parameter, hS, hN, Units.val_one, Matrix.det_one, one_pow,
    Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i]
  · rw [if_pos rfl]
  · intro l _ hl
    rw [if_neg hl, Units.val_one, one_pow]
  · simp

include e d hd he in
/-- The common eigenspace for the distinguished character of the
rotation, sign, and residual factors. -/
def lemma47InducingCharacterSubspace {U : Type} [AddCommGroup U] [Module ℂ U]
    (Z : TauCeti.Comodule ℂ B U) (A : ℕ) (k : Fin R → ℕ) : Submodule ℂ U :=
  ⨅ x : Rot, Module.End.eigenspace (atPoint (p x).ofConv Z) ((χ A k x : ℂˣ) : ℂ)

include e d hd he in
theorem mem_lemma47InducingCharacterSubspace {U : Type} [AddCommGroup U] [Module ℂ U]
    (Z : TauCeti.Comodule ℂ B U) (A : ℕ) (k : Fin R → ℕ) (v : U) :
    v ∈ lemma47InducingCharacterSubspace e d hd he Z A k ↔
      ∀ x : Rot, atPoint (p x).ofConv Z v = (χ A k x : ℂ) • v := by
  simp [lemma47InducingCharacterSubspace]

include e d hd he in
private theorem inducingCharacterSpace_finrank (A : ℕ) (k : Fin R → ℕ)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u = ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    {U : Type} [AddCommGroup U] [Module ℂ U] (Z : TauCeti.Comodule ℂ B U) (f : Y.obj.V →ₗ[ℂ] U)
    (hf : Function.Injective f)
    (heval : ∀ (x : Rot) (y : Y.obj.V), atPoint (p x).ofConv Z (f y) =
      ((∏ i, (lemma47RotationParameter x i : ℂ) ^ k i) *
        ((∏ i, (lemma47RotationSign x (.inl i) : ℂ) ^ A) *
          (∏ i, (lemma47RotationSign x (.inr i) : ℂ) ^ (A - 1)))) •
        f (atPoint x.2.2.ofConv (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction y))
    (hsupp : ∀ v : U, (∀ (i : Fin R) (z : ℂˣ), atPoint (pprobe i z) Z v = (z.val ^ k i) • v) →
      ∃ y, v = f y) :
    Module.finrank ℂ (lemma47InducingCharacterSubspace e d hd he Z A k) = 1 := by
  let L := lemma47InducingCharacterSubspace e d hd he Z A k
  have hv₀ : f u ≠ 0 := fun h ↦ hu (hf (h.trans (map_zero f).symm))
  have hL : L = Submodule.span ℂ {f u} := by
    apply le_antisymm
    · intro x hx
      have hx' := (mem_lemma47InducingCharacterSubspace e d hd he Z A k x).mp hx
      obtain ⟨y, hy⟩ := hsupp x fun i z ↦ by
        have h := hx' (planeRotationProbe i z)
        change atPoint (p (planeRotationProbe i z)).ofConv Z x = _ at h
        rw [planeRotationProbe_point e d hd he, planeRotationProbe_character] at h
        exact h
      have hyres (q : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
          atPoint q.ofConv (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction y =
            (((originalNativeSymplecticMatrixCoordinates m).points q).val.det ^ A) • y := by
        let g : Rot := (1, (1, q))
        have hpar (i : Fin R) : lemma47RotationParameter g i = 1 := map_one _
        have hsig (i : Fin j ⊕ Fin b) : (lemma47RotationSign g i : ℂ) = 1 := rfl
        have h := hx' g
        change atPoint (p g).ofConv Z x = _ at h
        rw [hy, heval g y, lemma47LowestCompactCharacter_apply] at h
        simp only [hpar, hsig, Units.val_one, one_pow, Finset.prod_const_one, one_mul, one_smul] at h
        apply hf
        rw [map_smul]
        exact h
      have hyD := lemma47OriginalDiagonalWeight_of_atPoint m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction (fun _ ↦ (A : ℤ)) y (by
        intro z
        let q := toConv (lemma47NativeDiagonalPoint m z)
        have hQ : ((originalNativeSymplecticMatrixCoordinates m).points q).val =
            Matrix.diagonal fun i ↦ (z i : ℂ) :=
          (lemma47NativeCompactHopfEquiv_atPoint m q).symm.trans (lemma47NativeDiagonalPoint_matrix m z)
        have h := hyres q
        rw [hQ, Matrix.det_diagonal, ← Finset.prod_pow] at h
        simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using h)
      have htrace : originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction (1 : Matrix (Fin m) (Fin m) ℂ) y =
          ((A : ℂ) * (m : ℂ)) • y := by
        rw [← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal, map_sum, LinearMap.sum_apply]
        simp only [hyD, Int.cast_natCast, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hspace := original_holomorphic_lowest_trace_space m Y hY (A : ℤ) u hu
        (fun X ↦ by simpa only [Int.cast_natCast] using hscalar X) hlower
      have hmem : y ∈ Submodule.span ℂ {u} := by
        rw [← hspace]
        exact Module.End.mem_eigenspace_iff.mpr (by simpa only [Int.cast_natCast] using htrace)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      rw [hy]
      exact Submodule.mem_span_singleton.mpr ⟨a, (map_smul f a u).symm.trans (congrArg f ha)⟩
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply (mem_lemma47InducingCharacterSubspace e d hd he Z A k (f u)).mpr
      intro g
      change atPoint (p g).ofConv Z (f u) = _
      rw [heval g u, lemma47OriginalScalarVector_atPoint m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction A u hscalar,
        map_smul, smul_smul, lemma47LowestCompactCharacter_apply]
      simp only [mul_assoc]
  change Module.finrank ℂ L = 1
  rw [hL, finrank_span_singleton hv₀]

include e d hd he in
/-- The distinguished eigenline is one-dimensional for the restriction
of the original compact inducing coefficient to the rotation subgroup. -/
theorem lemma47InducingCharacterSpace (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u = ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0) :
    let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    Module.finrank ℂ (lemma47InducingCharacterSubspace e d hd he Z.coaction A k) = 1 := by
  intro Z
  obtain ⟨f, hf, heval, hsupp⟩ := lemma47InducingTensorLines (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
  exact inducingCharacterSpace_finrank (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he A k Y hY u hu hscalar hlower Z.coaction f hf heval hsupp

end ClassicalFPP.SectionFour
