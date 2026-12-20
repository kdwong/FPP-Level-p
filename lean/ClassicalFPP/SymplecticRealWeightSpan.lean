import ClassicalFPP.SectionFourSymplecticCoroots
import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.SectionFourOriginalLowestCartan

/-! Real native coordinates and the intrinsic real span of the roots. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

/-- For a root system of type C in a specified coordinate basis, every
weight with real coordinates belongs to the real span of its roots.
The assertion also holds for the empty coordinate set. -/
theorem real_coordinates_mem_symplectic_rootSpan
    {I V N R : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup N] [Module ℂ N]
    (P : RootPairing R ℂ V N) (e : Basis I ℂ V)
    (he : Set.range P.root = symplecticCoordinateRoots e)
    (x : V) (hx : ∀ i, (e.repr x i).im = 0) : x ∈ P.rootSpan ℝ := by
  have hb (i : I) : e i ∈ P.rootSpan ℝ := by
    have hroot : (2 : ℂ) • e i ∈ Set.range P.root := by
      rw [he]
      exact ⟨Sum.inl i, Sum.inr i, by simp,
        by simp [signedCoordinateVector, two_smul]⟩
    have ht := (P.rootSpan ℝ).smul_mem (1 / 2 : ℝ) (Submodule.subset_span hroot)
    have ht' : (1 / 2 : ℝ) • ((2 : ℂ) • e i) = e i := by
      rw [two_smul, smul_add, ← add_smul]
      norm_num
    exact ht' ▸ ht
  have hsum : x = ∑ i, (e.repr x i).re • e i := by
    calc
      x = ∑ i, e.repr x i • e i := (e.sum_repr x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : e.repr x i = ((e.repr x i).re : ℂ) := Complex.ext rfl (hx i)
        calc
          e.repr x i • e i = ((e.repr x i).re : ℂ) • e i :=
            congrArg (fun z : ℂ ↦ z • e i) hi
          _ = (e.repr x i).re • e i := IsScalarTower.algebraMap_smul (R := ℝ) ℂ _ _
  rw [hsum]
  exact (P.rootSpan ℝ).sum_mem (fun i _ ↦ (P.rootSpan ℝ).smul_mem _ (hb i))

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The coordinate reality hypothesis in the original symplectic Cartan
implies the intrinsic reality required by the Langlands classification. -/
theorem originalNativeFull_real_mem_rootSpan
    (n : ℕ) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (psi : Module.Dual ℂ (originalNativeFullCartan n))
    (hpsi : ∀ i, ((originalNativeFullWeightBasis n).repr psi i).im = 0) :
    psi ∈ (originalLowestPositiveCartan n mu hmu).rootSystem.rootSpan ℝ :=
  real_coordinates_mem_symplectic_rootSpan
    (originalLowestPositiveCartan n mu hmu).rootSystem
    (originalNativeFullWeightBasis n) (originalNativeFull_rootSystem_range n) psi hpsi

end ClassicalFPP.SectionFour
