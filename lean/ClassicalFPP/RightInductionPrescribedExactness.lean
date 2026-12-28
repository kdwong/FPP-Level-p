import ClassicalFPP.PrescribedAmbientMultiplicity
import ClassicalFPP.NormalizedRightInductionExactSequence
import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RationalCompactCompleteReducibility
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups LieAlgebra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
local notation "I" => Q.rightCohomologicalInductionFunctor Q.degree

local instance {R U V : Type*} [CommRing R] [HopfAlgebra ℂ R]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    [TauCeti.Comodule ℂ R U] [TauCeti.Comodule ℂ R V] :
    AddCommGroup (Hom ℂ R U V) := Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For coefficients with a common parabolic grading, middle-degree
induction carries the inclusion of a short exact sequence to an
injection on the multiplicity of the prescribed shifted compact type. -/
theorem rightInduction_prescribedMultiplicity_injective_on_shortExact
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ)
    (S : ShortComplex L) (hS : S.ShortExact)
    (hscalar : ∀ x, S.X₂.action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (hfin : letI := τ.action; letI := S.X₂.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.X₂.V))
    (hz : IsZero (Q.rightCohomologicalInduction (Q.degree + 1) S.X₁)) :
    letI := δ.action; letI := ((I).obj S.X₁).coaction; letI := ((I).obj S.X₂).coaction
    Function.Injective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines ((I).map S.f)))) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have hi := injective_of_mono S.f
  have hp := surjective_of_epi S.g
  have hs₁ (x : S.X₁.V) : S.X₁.action Q.gradingInLevi x = (ξ C.compactGrading) • x := by
    apply hi
    exact ((morphism_intertwines S.f).1 Q.gradingInLevi x).trans
      ((hscalar (linearMap S.f x)).trans ((linearMap S.f).map_smul (ξ C.compactGrading) x).symm)
  have hs₃ (x : S.X₃.V) : S.X₃.action Q.gradingInLevi x = (ξ C.compactGrading) • x := by
    obtain ⟨y, rfl⟩ := hp x
    exact ((morphism_intertwines S.g).1 Q.gradingInLevi y).symm.trans
      ((congrArg (linearMap S.g) (hscalar y)).trans ((linearMap S.g).map_smul (ξ C.compactGrading) y))
  have comp (Z : L) (hs : ∀ x, Z.action Q.gradingInLevi x = (ξ C.compactGrading) • x) :
      letI := δ.action; letI := τ.action; letI := ((I).obj Z).coaction; letI := Z.coaction
      Hom ℂ A (Fin δ.dim → ℂ) ((I).obj Z).V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V :=
    Classical.choice (C.exists_ambientMultiplicityEquiv_leviMultiplicity_of_grading
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z δ τ ξ hδ hτ (by
        intro x
        change Q.leviDeterminantTwist Z.action Q.gradingInLevi x = _
        exact (Q.leviDeterminantTwist_apply Z.action Q.gradingInLevi x).trans (by
          rw [hs, add_smul] <;> rfl)))
  letI := δ.action
  letI := τ.action
  letI := S.X₁.coaction
  letI := S.X₂.coaction
  letI := S.X₃.coaction
  letI := ((I).obj S.X₁).coaction
  letI := ((I).obj S.X₂).coaction
  letI := ((I).obj S.X₃).coaction
  let f := toComoduleHom (morphism_intertwines S.f)
  let g := toComoduleHom (morphism_intertwines S.g)
  let f' := toComoduleHom (morphism_intertwines ((I).map S.f))
  let g' := toComoduleHom (morphism_intertwines ((I).map S.g))
  let m₁ := postcompose (U := Fin τ.dim → ℂ) f
  let m₂ := postcompose (U := Fin τ.dim → ℂ) g
  let m₁' := postcompose (U := Fin δ.dim → ℂ) f'
  let m₂' := postcompose (U := Fin δ.dim → ℂ) g'
  have he : Function.Exact f g :=
    LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp hS.exact).symm
  obtain ⟨hm₁, hm, hm₂⟩ := compactMultiplicity_exact (U := Fin τ.dim → ℂ)
    C.levi_isLinearlyReductive f g hi he hp
  have he' : Function.Exact f' g' := LinearMap.exact_iff.mpr
    ((shortComplex_exact_iff_range (S.map I)).mp
      (Q.rightCohomologicalInduction_exact_on_shortExact C.leviPoints l hl h₁ S hS Q.degree)).symm
  have hp' : Function.Surjective g' :=
    Q.rightCohomologicalInduction_surjective_on_shortExact C.leviPoints l hl h₁ S hS Q.degree hz
  have hm' : Function.Exact m₁' m₂' :=
    compactMultiplicity_exact_at_middle C.ambient_isLinearlyReductive f' g' he'
  have hm₂' : Function.Surjective m₂' := postcompose_surjective C.ambient_isLinearlyReductive g' hp'
  letI : FiniteDimensional ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.X₂.V) := hfin
  letI : FiniteDimensional ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.X₁.V) :=
    FiniteDimensional.of_injective m₁ hm₁
  letI : FiniteDimensional ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.X₃.V) :=
    FiniteDimensional.of_surjective m₂ hm₂
  let E₁ := comp S.X₁ hs₁
  let E₂ := comp S.X₂ hscalar
  let E₃ := comp S.X₃ hs₃
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₁).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₂).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₃).V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₁).V) := E₁.symm.finiteDimensional
  letI : FiniteDimensional ℂ (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₂).V) := E₂.symm.finiteDimensional
  letI : FiniteDimensional ℂ (Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₃).V) := E₃.symm.finiteDimensional
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := ℂ) m₂
  rw [← (LinearMap.exact_iff.mp hm).symm, LinearMap.range_eq_top.mpr hm₂,
    finrank_top, LinearMap.finrank_range_of_inj hm₁] at hdim
  have hdim' := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₂).V)
    (V₂ := Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₃).V) m₂'
  rw [← (LinearMap.exact_iff.mp hm').symm, LinearMap.range_eq_top.mpr hm₂', finrank_top,
    E₂.finrank_eq, E₃.finrank_eq] at hdim'
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₁).V)
    (V₂ := Hom ℂ A (Fin δ.dim → ℂ) ((I).obj S.X₂).V) m₁'
  rw [E₁.finrank_eq] at hrank
  change Function.Injective m₁'
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end ClassicalFPP.BottomLayerCartan
