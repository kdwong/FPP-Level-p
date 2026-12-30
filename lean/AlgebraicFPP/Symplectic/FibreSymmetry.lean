import AlgebraicFPP.Symplectic.FibreCartan
import AlgebraicFPP.Symplectic.MatrixPolarSymmetry

/-! Block symmetry in the coordinates of the ambient Cartan itself. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {x : ℝ}
  {n : ℕ} (D : Realization Q.l w) (e : Fin n ≃ {i // w i = x})
  (hd : ∀ H : Q.C.h, (D.matrix (LieSubalgebra.inclusion Q.cartan_le_levi H)).IsDiag)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (D.project e).comp (j)
local notation "S" => (D.project e).ker

variable [Nonempty (Fin n)] [Q.ambientPair.Presentation]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : Representations.{0} Q.leviPair)
  (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
  (v : X.V) (p : X.V →ₗ[ℂ] V) (hn : p v ≠ 0)

include hd hχ hn in
theorem symmetric (a : Basis I ℂ Q.C.h)
    (ha : ∀ i, D.matrix ((j) (a i)) = single i i 1)
    (s : I → Bool) (W : I → ℂ)
    (hdiag : ∀ i, ScalarOn X.action v p ((j) (a i)) (W i))
    (hoff : ∀ i k, i ≠ k → w i = w k → s i = s k →
      ∀ Y, D.matrix Y = single i k 1 → ScalarOn X.action v p Y 0)
    (m : ℂ) (R : Frame (fun i ↦ s (e i).val)) (b : Bool)
    (hb : b = true → ∀ i, R.mate i ≠ i)
    (hw : ∀ i, W (e i).val + W (e (R.permutation b i)).val = 2*m) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, a.dualBasis.repr lam (e (σ i)).val =
      2*m - a.dualBasis.repr lam (e i).val := by
  have he (i k : Fin n) :
      D.matrix (D.product e (single i k 1,0)) = single (e i).val (e k).val 1 :=
    D.product_single e i k
  have hdi (i : Fin n) : ScalarOn X.action v p (D.product e (single i i 1,0))
      (W (e i).val) := by
    rw [D.inj ((he i i).trans (ha (e i).val).symm)]
    exact hdiag _
  have hof (i k : Fin n) (hik : i ≠ k) (hs : s (e i).val = s (e k).val) :
      ScalarOn X.action v p (D.product e (single i k 1,0)) 0 :=
    hoff _ _ (fun h ↦ hik (e.injective (Subtype.ext h)))
      ((e i).property.trans (e k).property.symm) hs _ (he i k)
  obtain ⟨σ,hσ⟩ := R.symmetric_parameter Q n (D.product e) (D.diagonal (Q := Q) e hd)
    (D.diagonal_square (Q := Q) e hd) b X lam hχ v p hn
    (fun i ↦ W (e i).val) m hw hdi hb hof
  refine ⟨σ,fun i ↦ ?_⟩
  simpa only [D.parameter (Q := Q) e hd a ha] using hσ i

end ClassicalFPP.PolarRestriction.Fibre.Realization
