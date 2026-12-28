import ClassicalFPP.ExteriorGradingSpectrum
import ClassicalFPP.PairFiniteDual
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open Module Module.End TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

open ClassicalFPP.LieCochain

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W] [FiniteDimensional ℂ W]
  (H : AlgebraicGroupLieAlgebra ℂ B)

local notation "A[" V "]" => CompactHecke.comoduleAction V (toConv (tangentFunctional B H))

/-- For a tensor product of finite-dimensional representations with
diagonalizable infinitesimal actions, real lower bounds for the two spectra
add. -/
theorem differential_tensor_eigenspace_lower_bound
    (v₀ w₀ : ℝ)
    (hv : (⨆ a : ℂ, (A[V]).eigenspace a) = ⊤)
    (hw : (⨆ b : ℂ, (A[W]).eigenspace b) = ⊤)
    (hvl : ∀ a : ℂ, a.re < v₀ → (A[V]).eigenspace a = ⊥)
    (hwl : ∀ b : ℂ, b.re < w₀ → (A[W]).eigenspace b = ⊥) :
    letI := tensor ℂ B V W
    (⨆ z : ℂ, (A[V ⊗[ℂ] W]).eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < v₀ + w₀ → (A[V ⊗[ℂ] W]).eigenspace z = ⊥ := by
  classical
  let _ := tensor ℂ B V W
  obtain ⟨J, b, d, hd⟩ := exists_eigenbasis_of_iSup_eq_top (A[V]) hv
  obtain ⟨K, c, e, he⟩ := exists_eigenbasis_of_iSup_eq_top (A[W]) hw
  let _ : Fintype J := FiniteDimensional.fintypeBasisIndex b
  let _ : Fintype K := FiniteDimensional.fintypeBasisIndex c
  let E := b.tensorProduct c
  let wt : J × K → ℂ := fun ij ↦ d ij.1 + e ij.2
  have ht (ij : J × K) : A[V ⊗[ℂ] W] (E ij) = wt ij • E ij := by
    obtain ⟨i, j⟩ := ij
    have hE : E (i, j) = b i ⊗ₜ[ℂ] c j := Basis.tensorProduct_apply' b c (i, j)
    rw [hE]
    change coactComponent (tangentFunctional B H) (b i ⊗ₜ[ℂ] c j) =
      (d i + e j) • (b i ⊗ₜ[ℂ] c j)
    rw [differential_tensor H]
    change A[V] (b i) ⊗ₜ[ℂ] c j + b i ⊗ₜ[ℂ] A[W] (c j) = _
    simp only [hd, he, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]
  constructor
  · rw [eq_toLin_diagonal_of_eigenbasis (A[V ⊗[ℂ] W]) E wt ht]
    exact Matrix.iSup_eigenspace_toLin_diagonal_eq_top wt E
  · intro z hz
    apply eigenspace_eq_bot_of_lt_eigenbasis_bound (A[V ⊗[ℂ] W]) E wt ht _ hz
    intro ij
    have hd' : v₀ ≤ (d ij.1).re := le_of_not_gt fun h ↦ b.ne_zero ij.1
      ((Submodule.mem_bot ℂ).mp (hvl _ h ▸ mem_eigenspace_iff.mpr (hd ij.1)))
    have he' : w₀ ≤ (e ij.2).re := le_of_not_gt fun h ↦ c.ne_zero ij.2
      ((Submodule.mem_bot ℂ).mp (hwl _ h ▸ mem_eigenspace_iff.mpr (he ij.2)))
    exact (Complex.add_re _ _).symm ▸ add_le_add hd' he'

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule

universe u
variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- A real upper bound for the infinitesimal weights of a finite-dimensional
joint module gives the opposite lower bound for its contragredient. -/
theorem finiteDualModule_eigenspace_lower_bound (x : g) (c : ℝ)
    (hT : (⨆ z : ℂ, (T.action x).eigenspace z) = ⊤)
    (hbound : ∀ z : ℂ, c < z.re → (T.action x).eigenspace z = ⊥) :
    (⨆ z : ℂ, ((finiteDualModule hB T).action x).eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < -c → ((finiteDualModule hB T).action x).eigenspace z = ⊥ := by
  classical
  obtain ⟨J, b, d, hd⟩ := exists_eigenbasis_of_iSup_eq_top (T.action x) hT
  let _ : Fintype J := FiniteDimensional.fintypeBasisIndex b
  let E := b.dualBasis
  let wt : J → ℂ := fun i ↦ -d i
  have he (i : J) : (finiteDualModule hB T).action x (E i) = wt i • E i := by
    apply b.ext
    intro j
    change (show Dual ℂ T.V from (finiteDualModule hB T).action x (b.dualBasis i)) (b j) =
      ((-d i) • b.dualBasis i) (b j)
    rw [finiteDualModule_action_apply, hd j, map_smul, LinearMap.smul_apply,
      Basis.dualBasis_apply_self]
    by_cases h : j = i
    · subst j
      simp [neg_smul]
    · simp [h]
  constructor
  · rw [eq_toLin_diagonal_of_eigenbasis ((finiteDualModule hB T).action x) E wt he]
    exact Matrix.iSup_eigenspace_toLin_diagonal_eq_top wt E
  · intro z hz
    apply eigenspace_eq_bot_of_lt_eigenbasis_bound ((finiteDualModule hB T).action x) E wt he _ hz
    intro i
    have hi : (d i).re ≤ c := le_of_not_gt fun h ↦ b.ne_zero i
      ((Submodule.mem_bot ℂ).mp (hbound _ h ▸ mem_eigenspace_iff.mpr (hd i)))
    change -c ≤ (-d i).re
    rw [Complex.neg_re]
    exact neg_le_neg hi

end ClassicalFPP.Representations
