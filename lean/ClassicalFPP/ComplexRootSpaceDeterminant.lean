import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterPositiveRoots
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The determinant formula for sums of distinct complex root spaces.
This is the complex-scalar version of the existing real split-Cartan
formula `SplitCartan.det_eq_prod_of_rootSpace_scalars`. -/

noncomputable section
open LieAlgebra LieModule Module
open scoped Classical BigOperators
set_option autoImplicit false

namespace ClassicalFPP

/-- The sum of a family of distinct one-dimensional root spaces has a basis
with one vector in each root space. -/
theorem exists_basis_of_rootLines
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    {I : Type*} (alpha : I → h.root) (halpha : Function.Injective alpha)
    (V : Submodule ℂ g)
    (hV : V = ⨆ i, (rootSpace h ((alpha i).1 : h → ℂ)).toSubmodule)
    (hd : ∀ i, finrank ℂ (rootSpace h ((alpha i).1 : h → ℂ)).toSubmodule = 1) :
    ∃ b : Basis I ℂ V, ∀ i, (b i : g) ∈ rootSpace h ((alpha i).1 : h → ℂ) := by
  choose x hx hxne using (fun i ↦ (alpha i).1.exists_ne_zero)
  let v (i : I) : V :=
    ⟨x i, hV ▸ (le_iSup (fun j ↦ (rootSpace h ((alpha j).1 : h → ℂ)).toSubmodule) i) (hx i)⟩
  have hi : iSupIndep (fun i ↦ (rootSpace h ((alpha i).1 : h → ℂ)).toSubmodule) := by
    rw [LieSubmodule.iSupIndep_toSubmodule]
    exact (iSupIndep_genWeightSpace' ℂ h g).comp (Subtype.val_injective.comp halpha)
  have hli : LinearIndependent ℂ v :=
    (hi.linearIndependent _ hx hxne).of_comp V.subtype
  have hspan : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range v) := by
    apply (Submodule.map_le_map_iff_of_injective V.subtype_injective _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    change V ≤ Submodule.span ℂ (Set.range x)
    rw [hV]
    refine iSup_le fun i ↦ ?_
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (hd i) (hx i) (hxne i)]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  let b := Basis.mk hli hspan
  have hb (i : I) : b i = v i := Basis.mk_apply hli hspan i
  exact ⟨b, fun i ↦ (hb i).symm ▸ hx i⟩

/-- A sum of distinct complex root spaces has a basis with one vector in
each specified root space. -/
theorem exists_basis_of_complex_rootSpaces
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    {I : Type*} (alpha : I → h.root) (halpha : Function.Injective alpha)
    (V : Submodule ℂ g)
    (hV : V = ⨆ i, (rootSpace h ((alpha i).1 : h → ℂ)).toSubmodule) :
    ∃ b : Basis I ℂ V, ∀ i, (b i : g) ∈ rootSpace h ((alpha i).1 : h → ℂ) :=
  exists_basis_of_rootLines h alpha halpha V hV fun i ↦
    IsKilling.finrank_rootSpace_eq_one (alpha i).1 (h.isNonZero_coe_root (alpha i))

/-- An endomorphism acting by c i on each distinct root line has
determinant equal to the product of these scalars. -/
theorem det_eq_prod_of_complex_rootSpace_scalars
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    {I : Type*} [Fintype I] (alpha : I → h.root) (halpha : Function.Injective alpha)
    (V : Submodule ℂ g)
    (hV : V = ⨆ i, (rootSpace h ((alpha i).1 : h → ℂ)).toSubmodule)
    (T : Module.End ℂ V) (c : I → ℂ)
    (hT : ∀ (i : I) (v : V), (v : g) ∈ rootSpace h ((alpha i).1 : h → ℂ) →
      T v = c i • v) :
    LinearMap.det T = ∏ i, c i := by
  obtain ⟨b, hb⟩ := exists_basis_of_complex_rootSpaces h alpha halpha V hV
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT j (b j) (hb j), map_smul, Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne c hij, Finsupp.single_eq_of_ne hij]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]

end ClassicalFPP

