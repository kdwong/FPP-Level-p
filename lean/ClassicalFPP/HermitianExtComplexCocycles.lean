import ClassicalFPP.HermitianExtTranspose

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke
open scoped ComplexConjugate

namespace ClassicalFPP.Representations
universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (X T : Representations.{u} P) (R : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "N" => injectiveExtCochains (R := ℂ) (I) T
local notation "M" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (D) (op T))
local notation "tr" => restrictedHermitianTranspose γ hB hP

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 560000 in
/-- The actual complex Hom--Ext identifications intertwine additive Hermitian Ext
transposition with termwise transposition and its full vector evaluation, in every degree. -/
theorem exists_hermitianExtTranspose_complex_cocycle (n : ℕ) (α : (N).cycles n) :
    ∃ θ : (M).cycles n,
      hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n
          ((injectiveHomologyIsoExt (R := ℂ) (I) T n).hom ((N).homologyπ n α)) =
        (projectiveHomologyIsoExt (R := ℂ) R ((D).obj (op T)) n).hom ((M).homologyπ n θ) ∧
      (M).iCycles n θ = tr ((N).iCycles n α) ∧
      ∀ (x : (R.complex.X n).V) (t : T.V),
        restrictedHermitianEvaluation T γ hB hP (linearMap ((M).iCycles n θ) x) t =
          conj (restrictedHermitianEvaluation (R.complex.X n) γ hB hP
            (linearMap ((N).iCycles n α) t) x) := by
  let f : T ⟶ (I).cocomplex.X n := (N).iCycles n α
  have hf : f ≫ (I).cocomplex.d n (n + 1) = 0 :=
    congrArg (fun F ↦ F α) ((N).iCycles_d n (n + 1))
  let g := tr f
  have hg : R.complex.d (n + 1) n ≫ g = 0 := by
    have hf' : f ≫ (D).map (R.complex.d (n + 1) n).op = 0 := hf
    calc
      _ = tr (f ≫ (D).map (R.complex.d (n + 1) n).op) :=
        (restrictedHermitianTranspose_postcompose γ hB hP f _).symm
      _ = tr (0 : T ⟶ (D).obj (op (R.complex.X (n + 1)))) := congrArg _ hf'
      _ = 0 := (restrictedHermitianTransposeAddEquiv γ hB hP T (R.complex.X (n + 1))).map_zero
  let θ := (M).cyclesMk g (n + 1) (CochainComplex.next ℕ n) hg
  have ht : (M).iCycles n θ = g := (M).i_cyclesMk g (n + 1) (CochainComplex.next ℕ n) hg
  refine ⟨θ, ?_, ht, ?_⟩
  · cases n with
    | zero =>
      obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' (I).isLimitKernelFork f hf
      change a ≫ (I).ι.f 0 = f at ha
      have hα : (N).iCycles 0 α = a ≫ (I).ι.f 0 := ha.symm
      have hg₀ : g = R.π.f 0 ≫ tr a := by
        change tr f = _
        rw [← ha, restrictedHermitianDual_injectiveResolution_ι_zero]
        exact restrictedHermitianTranspose_postcompose γ hB hP a (R.π.f 0)
      rw [injectiveHomologyIsoExt_apply_cycle_zero (R := ℂ) (I) T α a hα,
        projectiveHomologyIsoExt_apply_cycle_zero (R := ℂ) R ((D).obj (op T)) θ (tr a) (ht.trans hg₀)]
      exact hermitianExtTransposeEquiv_mk₀ γ hB hP l hl h₁ X T R a
    | succ n =>
      rw [injectiveHomologyIsoExt_apply_cycle_succ (R := ℂ) (I) T n α f rfl hf,
        projectiveHomologyIsoExt_apply_cycle_succ (R := ℂ) R ((D).obj (op T)) n θ g ht hg]
      exact hermitianExtTransposeEquiv_extMk_succ γ hB hP l hl h₁ X T R n f hf
  · intro x t
    rw [ht]
    exact restrictedHermitianTranspose_evaluation γ hB hP f x t

end ClassicalFPP.Representations
