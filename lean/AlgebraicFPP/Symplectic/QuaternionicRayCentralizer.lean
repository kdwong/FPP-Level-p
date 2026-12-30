import AlgebraicFPP.Symplectic.QuaternionicRealValue
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMatrixTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicLieCentralizer
import ClassicalFPP.MatrixCentralizerHopfIdeal
import Mathlib.LinearAlgebra.Lagrange

/-! Compact centralizers refining an eigenspace partition, as Hopf ideals. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive.QuaternionicRay

attribute [local instance 100] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A₀" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "H" d:arg => ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)
local notation "w" => quaternionicOrdinaryCanonicalSplitEigenvalues s m

local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "matrixCoordinates" => quaternionicOrdinaryCanonicalMatrixEquiv s m

theorem matrixSplit (d : Fin s → ℝ) :
    matrixCoordinates (quaternionicResidualSplitElement s m d).val.val =
      Matrix.diagonal (fun i ↦ (w d i : ℂ)) := by
  exact (quaternionicOrdinaryCanonicalMatrixEquiv_lie s m
    (quaternionicResidualSplitElement s m d).val).trans
      (quaternionicOrdinaryCanonicalLieEquiv_split s m d)

theorem diagonalEvaluation (d : A₀ ⊕ A₀ → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add, Matrix.diagonal_add]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_pow]
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.diagonal_mul, Polynomial.eval_monomial, hij]

theorem matrixPolynomial (d e : Fin s → ℝ)
    (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
    ∃ p : Polynomial ℂ,
      Polynomial.aeval (quaternionicResidualSplitElement s m d).val.val p =
        (quaternionicResidualSplitElement s m e).val.val := by
  let nodes : Finset ℂ := Finset.univ.image (fun i : A₀ ⊕ A₀ ↦ (w d i : ℂ))
  have hNode (i : A₀ ⊕ A₀) : (w d i : ℂ) ∈ nodes :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let representative (z : ℂ) (hz : z ∈ nodes) : A₀ ⊕ A₀ :=
    Classical.choose (Finset.mem_image.mp hz)
  have hRepresentative (z : ℂ) (hz : z ∈ nodes) :
      (w d (representative z hz) : ℂ) = z :=
    (Classical.choose_spec (Finset.mem_image.mp hz)).2
  let values (z : ℂ) : ℂ := if hz : z ∈ nodes then (w e (representative z hz) : ℂ) else 0
  have hValue (i : A₀ ⊕ A₀) : values (w d i : ℂ) = (w e i : ℂ) := by
    rw [show values (w d i : ℂ) = (w e (representative (w d i : ℂ) (hNode i)) : ℂ) from
      dif_pos (hNode i)]
    exact congrArg Complex.ofReal (hblock _ i
      (Complex.ofReal_injective (hRepresentative (w d i : ℂ) (hNode i))))
  let p := Lagrange.interpolate nodes (fun z : ℂ ↦ z) values
  have hEvaluation (i : A₀ ⊕ A₀) : p.eval (w d i : ℂ) = (w e i : ℂ) := by
    change (Lagrange.interpolate nodes (fun z : ℂ ↦ z) values).eval (w d i : ℂ) = _
    rw [Lagrange.eval_interpolate_at_node values (fun _ _ _ _ h ↦ h) (hNode i)]
    exact hValue i
  refine ⟨p, (matrixCoordinates).injective ?_⟩
  have hMap := DFunLike.congr_fun
    (Polynomial.aeval_algHom (matrixCoordinates).toAlgHom
      (quaternionicResidualSplitElement s m d).val.val) p
  calc
    matrixCoordinates (Polynomial.aeval (quaternionicResidualSplitElement s m d).val.val p) =
        Polynomial.aeval (matrixCoordinates (quaternionicResidualSplitElement s m d).val.val) p := hMap.symm
    _ = matrixCoordinates (quaternionicResidualSplitElement s m e).val.val := by
      rw [matrixSplit, diagonalEvaluation, matrixSplit]
      exact congrArg Matrix.diagonal (funext hEvaluation)

theorem polynomialCentralizer {I B : Type} [Fintype I] [DecidableEq I]
    [CommRing B] [Algebra ℂ B] (M : Matrix I I B) (D E : Matrix I I ℂ)
    (p : Polynomial ℂ) (hp : Polynomial.aeval D p = E) :
    matrixCentralizerIdeal M E ≤ matrixCentralizerIdeal M D := by
  let J := matrixCentralizerIdeal M D
  let R := B ⧸ J
  let q : B →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ J
  have hKer : J ≤ RingHom.ker q.toRingHom := fun _ hz ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hComm := (matrixCentralizerIdeal_le_ker_iff M D q).mp hKer
  have hEval := DFunLike.congr_fun (Polynomial.aeval_algHom (Algebra.ofId ℂ R).mapMatrix D) p
  change Polynomial.aeval (D.map (algebraMap ℂ R)) p =
    (Polynomial.aeval D p).map (algebraMap ℂ R) at hEval
  have hImage := hEval.trans (congrArg (fun X : Matrix I I ℂ ↦ X.map (algebraMap ℂ R)) hp)
  have hPolynomial (g : Polynomial ℂ) :
      Commute (M.map q.toRingHom) (Polynomial.aeval (D.map (algebraMap ℂ R)) g) := by
    induction g using Polynomial.induction_on' with
    | add g k hg hk => simpa only [map_add] using hg.add_right hk
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_right r _).mul_right (hComm.pow_right n)
  have he : Commute (M.map q.toRingHom) (E.map (algebraMap ℂ R)) :=
    hImage ▸ hPolynomial p
  have heKer := (matrixCentralizerIdeal_le_ker_iff M E q).mpr he
  exact fun _ hz ↦ Ideal.Quotient.eq_zero_iff_mem.mp (heKer hz)

theorem originalSplit (d : Fin s → ℝ) :
    (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _) (H d)).val =
      (quaternionicResidualSplitElement s m d).val.val :=
  congrArg Subtype.val (quaternionicSymplecticComplexification_real ε
    (signaturePlaneSign_square _ _) (quaternionicResidualSplitElement s m d))

theorem centralizerIdealLe (d e : Fin s → ℝ)
    (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j) :
    quaternionicLieCentralizerHopfIdeal (s + m) s (H e) ≤
      quaternionicLieCentralizerHopfIdeal (s + m) s (H d) := by
  apply TauCeti.HopfIdeal.toIdeal_le_toIdeal.mp
  rw [quaternionicLieCentralizerHopfIdeal_toIdeal,
    quaternionicLieCentralizerHopfIdeal_toIdeal, originalSplit, originalSplit]
  exact (matrixPolynomial s m d e hblock).elim fun p hp ↦
    polynomialCentralizer (quaternionicCompactProductMatrix (s + m) s) _ _ p hp

end ClassicalFPP.SectionFive.QuaternionicRay
