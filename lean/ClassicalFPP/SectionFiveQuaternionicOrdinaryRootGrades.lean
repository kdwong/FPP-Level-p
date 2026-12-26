import ClassicalFPP.SectionFiveQuaternionicOrdinaryRhoTransport

/-! The zero-grade roots and the central Cartan direction of each quaternionic line. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "e" => quaternionicOrdinaryFullCartanEquiv s m
local notation "c" => quaternionicOrdinaryCanonicalSplitWeights s m (quaternionicResidualRegularParameters s)
local notation "q" => quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicResidualRegularParameters s)
local notation "Y" => quaternionicOrdinarySplitCartanElement s m
local notation "T" => quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryChamberCoordinates s m)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem signed_ofReal {J : Type*} (a : J → ℝ) (u : J ⊕ J) :
    nativeSignedDiagonal (fun i ↦ (a i : ℂ)) u =
      (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u : ℂ) := by
  cases u <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]

private theorem zero_difference_of_equal_grade {J V : Type*}
    (f : V → ℂ) (coords : V → J → ℂ) (Y₀ Z₀ : V) (u v : J ⊕ J)
    (g z : J → ℝ)
    (hf : ∀ H, f H = nativeSignedDiagonal (coords H) u - nativeSignedDiagonal (coords H) v)
    (hY : coords Y₀ = fun j ↦ (g j : ℂ)) (hZ : coords Z₀ = fun j ↦ (z j : ℂ))
    (hg : OrdinaryInduction.splitDiagonalWeights (R := ℝ) g u =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) g v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) z u =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) z v)
    (hzero : (f Y₀).re = 0) : f Z₀ = 0 := by
  have hy := hf Y₀
  rw [hY, signed_ofReal, signed_ofReal] at hy
  have hr := congrArg Complex.re hy
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  have heq := sub_eq_zero.mp (hr.symm.trans hzero)
  have hz := hf Z₀
  rw [hZ, signed_ofReal, signed_ofReal, hg heq, sub_self] at hz
  exact hz

/-- Every root of the actual full Cartan is a difference of two distinct
signed defining coordinates, simultaneously on all Cartan elements. -/
theorem quaternionicOrdinaryRoot_signedCoordinates (α : (h).root) :
    ∃ u v : A ⊕ A, u ≠ v ∧ ∀ H : h,
      α.val H = nativeSignedDiagonal (quaternionicOrdinaryCartanCoordinates s m H) u -
        nativeSignedDiagonal (quaternionicOrdinaryCartanCoordinates s m H) v := by
  obtain ⟨u, v, huv, hα⟩ := minuscule_root_signed_coordinates
    (I := A) (quaternionicOrdinaryCartanRootEquiv s m α)
  refine ⟨u, v, huv, fun H ↦ ?_⟩
  exact (quaternionicOrdinaryCartanRootEquiv_eval s m α H).symm.trans (hα ((e) H))

/-- The split element has exactly the prescribed repeated line coordinates. -/
theorem quaternionicOrdinaryCartanCoordinates_split :
    quaternionicOrdinaryCartanCoordinates s m Y = fun i ↦ (c i : ℂ) := by
  funext i
  have he := (quaternionicOrdinaryCartan_matrix s m Y).symm.trans
    (quaternionicOrdinarySplitElement_matrix s m)
  have hv := congrArg (fun M ↦ M (Sum.inl i) (Sum.inl i)) he
  simpa only [Matrix.diagonal_apply_eq, nativeSignedDiagonal,
    quaternionicOrdinaryCanonicalSplitEigenvalues,
    OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Algebra.algebraMap_self_apply] using hv

/-- Coordinates of the central diagonal in one two-dimensional line factor. -/
def quaternionicOrdinaryLineCenterCoordinates (i : Fin s) : A → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (Pi.single i 1) (Pi.single i 1))

/-- The central Cartan vector of one quaternionic line, in the original Cartan. -/
def quaternionicOrdinaryLineCenter (i : Fin s) : h :=
  quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryLineCenterCoordinates s m i)

private def splitInteger : A ⊕ A → ℤ :=
  Sum.elim
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun j ↦ (j.val : ℤ) + 1) (fun j ↦ (j.val : ℤ) + 1)))
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun j ↦ -((j.val : ℤ) + 1)) (fun j ↦ -((j.val : ℤ) + 1))))

private theorem splitInteger_cast (u : A ⊕ A) : q u = (splitInteger s m u : ℝ) := by
  rcases u with (j | (j | j)) | (j | (j | j)) <;>
    simp [quaternionicOrdinaryCanonicalSplitEigenvalues,
      quaternionicOrdinaryCanonicalSplitWeights, quaternionicResidualRegularParameters,
      OrdinaryInduction.splitDiagonalWeights, splitInteger]

private theorem equal_split_center (i : Fin s) (u v : A ⊕ A) (huv : q u = q v) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicOrdinaryLineCenterCoordinates s m i) u =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicOrdinaryLineCenterCoordinates s m i) v := by
  classical
  rw [splitInteger_cast, splitInteger_cast] at huv
  have hi : splitInteger s m u = splitInteger s m v := by exact_mod_cast huv
  rcases u with (j | (j | j)) | (j | (j | j)) <;>
    rcases v with (k | (k | k)) | (k | (k | k)) <;>
    simp only [splitInteger, Sum.elim_inl, Sum.elim_inr,
      OrdinaryInduction.splitDiagonalWeights, quaternionicOrdinaryLineCenterCoordinates,
      Algebra.algebraMap_self_apply, neg_zero] at hi ⊢
  all_goals first | rfl | omega | (have hjk : j = k := Fin.ext (by omega); subst k; rfl)

attribute [local irreducible] quaternionicOrdinaryFullCartan

/-- Every zero-grade root vanishes on the central Cartan vector of each line. -/
theorem quaternionicOrdinaryZeroRoot_lineCenter (α : (h).root) (i : Fin s)
    (hα : (α.val Y).re = 0) : α.val (quaternionicOrdinaryLineCenter s m i) = 0 := by
  obtain ⟨u, v, _, he⟩ := quaternionicOrdinaryRoot_signedCoordinates s m α
  exact zero_difference_of_equal_grade (fun H : h ↦ α.val H)
    (quaternionicOrdinaryCartanCoordinates s m) Y (quaternionicOrdinaryLineCenter s m i) u v
    c (quaternionicOrdinaryLineCenterCoordinates s m i) he
    (quaternionicOrdinaryCartanCoordinates_split s m)
    (quaternionicOrdinaryCartanCoordinates_parameter s m _)
    (equal_split_center s m i u v) hα

private theorem root_grade_re (α : (h).root) :
    ∃ u v : A ⊕ A, u ≠ v ∧
      (α.val T).re = OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicOrdinaryChamberCoordinates s m) u -
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicOrdinaryChamberCoordinates s m) v ∧
      (α.val Y).re = q u - q v := by
  obtain ⟨u, v, huv, he⟩ := quaternionicOrdinaryRoot_signedCoordinates s m α
  refine ⟨u, v, huv, ?_, ?_⟩
  · rw [he, quaternionicOrdinaryCartanCoordinates_parameter, signed_ofReal, signed_ofReal,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  · rw [he, quaternionicOrdinaryCartanCoordinates_split, signed_ofReal, signed_ofReal,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    rfl

/-- Fine positive roots have nonnegative original split grade. -/
theorem quaternionicOrdinaryPositiveRoot_split_nonnegative (α : (h).root)
    (hp : 0 < (α.val T).re) : 0 ≤ (α.val Y).re := by
  obtain ⟨u, v, _, hf, hc⟩ := root_grade_re s m α
  rw [hf] at hp
  rw [hc]
  exact quaternionicOrdinaryChamber_refines_split s m u v hp

/-- Strictly positive original split roots are positive in the prescribed fine chamber. -/
theorem quaternionicOrdinarySplitPositiveRoot_positive (α : (h).root)
    (hp : 0 < (α.val Y).re) : 0 < (α.val T).re := by
  obtain ⟨u, v, _, hf, hc⟩ := root_grade_re s m α
  have hn := (quaternionicResidualOrdinaryPositiveCartan s m).regular α
  by_contra hnonpos
  have hrev : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicOrdinaryChamberCoordinates s m) v -
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicOrdinaryChamberCoordinates s m) u := by
    change (α.val T).re ≠ 0 at hn
    rw [hf] at hnonpos hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · linarith only [hneg]
    · exact (hnonpos hpos).elim
  have hs := quaternionicOrdinaryChamber_refines_split s m v u hrev
  rw [hc] at hp
  linarith

end ClassicalFPP.SectionFive
