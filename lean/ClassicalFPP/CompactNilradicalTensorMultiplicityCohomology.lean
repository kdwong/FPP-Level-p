import ClassicalFPP.CompactNilradicalRationalDifferential
import ClassicalFPP.PairMultiplicityCohomology

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ U S : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup U] [Module ℂ U]
  [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "N" => P.k.comap Q.u.incl
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cC" => Representations.tensorCoefficientCochainCoaction hB cN (S := S) Y
local notation "e" => Q.compactNilradicalTensorCochainEval hC hB Y S

/-- The rational multiplicity cochain space for a tensor coefficient. -/
abbrev compactNilradicalTensorMultiplicity (U : Type u) [AddCommGroup U] [Module ℂ U]
    [TauCeti.Comodule ℂ B U] (S : Type u) [AddCommGroup S] [Module ℂ S]
    [TauCeti.Comodule ℂ B S] (n : ℕ) :=
  letI := Representations.tensorCoefficientCochainCoaction hB cN (S := S) Y n
  Hom ℂ B U (Cochain N (S ⊗[ℂ] Y.V) n)

local notation "C" => Q.compactNilradicalTensorMultiplicity hC hB Y U S

local instance homAddCommGroup (V : Type u) [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] : AddCommGroup (Hom ℂ B U V) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance tensorMultiplicityAddCommGroup (n : ℕ) : AddCommGroup (C n) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The differential of the tensor multiplicity complex. -/
def compactNilradicalTensorMultiplicityDifferential (n : ℕ) : C n →ₗ[ℂ] C (n + 1) :=
  letI := cC n
  letI := cC (n + 1)
  postcompose (Q.compactNilradicalTensorDifferential hC hB (S := S) Y n)

local notation "d" => Q.compactNilradicalTensorMultiplicityDifferential hC hB Y (U := U) (S := S)

/-- The incoming differential, zero in degree zero. -/
def compactNilradicalTensorMultiplicityIncoming : (n : ℕ) → C (n - 1) →ₗ[ℂ] C n
  | 0 => 0
  | n + 1 => d n

local notation "b" => Q.compactNilradicalTensorMultiplicityIncoming hC hB Y (U := U) (S := S)

private def evaluationMultiplicityEquiv (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    letI := ((J).term n).coaction
    Hom ℂ B U (S ⊗[ℂ] ((J).term n).V) ≃ₗ[ℂ] C n := by
  letI := ((J).term n).coaction
  letI := cC n
  let E : Hom ℂ B (S ⊗[ℂ] ((J).term n).V) (Cochain N (S ⊗[ℂ] Y.V) n) :=
    ⟨(e n).toLinearMap, Q.compactNilradicalTensorCochainEval_colinear hC hB Y S inferInstance n⟩
  exact LinearEquiv.ofBijective (postcompose E)
    ⟨postcompose_injective E (e n).injective, postcompose_surjective hred E (e n).surjective⟩

local notation "E" => Q.evaluationMultiplicityEquiv hC hB Y (U := U) (S := S)

private theorem evaluationMultiplicityEquiv_d (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    letI := ((J).term n).coaction
    letI := ((J).term (n + 1)).coaction
    ∀ f : Hom ℂ B U (S ⊗[ℂ] ((J).term n).V),
      E hred (n + 1) (postcompose (Hom.tensorMap (Hom.id ℂ B S)
        (Representations.toComoduleHom ((J).intertwines n))) f) = d n (E hred n f) := by
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  letI := cC n
  letI := cC (n + 1)
  intro f
  apply Hom.ext
  intro u
  exact LinearMap.congr_fun (Q.compactNilradicalTensorCochainEval_d hC hB Y S n) (f u)

set_option maxHeartbeats 530000 in
/-- Cohomology of the alternating tensor multiplicity cochains is the
corresponding multiplicity space of tensor compact nilradical cohomology. -/
theorem nonempty_compactNilradicalTensorMultiplicityCohomologyEquiv
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    letI := ((J).cohomology n).coaction
    Nonempty (linearCohomology (b n) (d n) ≃ₗ[ℂ] Hom ℂ B U (S ⊗[ℂ] ((J).cohomology n).V)) := by
  letI := ((J).term (n - 1)).coaction
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  letI := ((J).cohomology n).coaction
  let d₀ := postcompose (U := U) (Hom.tensorMap (Hom.id ℂ B S) (Representations.toComoduleHom
    (Representations.morphism_intertwines ((J).incoming n))))
  let d₁ := postcompose (U := U)
    (Hom.tensorMap (Hom.id ℂ B S) (Representations.toComoduleHom ((J).intertwines n)))
  have h₀ : ∀ f, E hred n (d₀ f) = b n (E hred (n - 1) f) := by
    cases n with
    | zero =>
        intro f
        have hz : d₀ f = 0 := by
          apply Hom.ext
          intro u
          change (0 : ((J).term 0).V →ₗ[ℂ] ((J).term 0).V).lTensor S (f u) = 0
          rw [LinearMap.lTensor_zero, LinearMap.zero_apply]
        rw [hz, map_zero]
        rfl
    | succ n => exact Q.evaluationMultiplicityEquiv_d hC hB Y (U := U) (S := S) hred n
  let F := linearCohomologyCongr d₀ d₁ (b n) (d n) (E hred (n - 1))
    (E hred n) (E hred (n + 1)) h₀
    (Q.evaluationMultiplicityEquiv_d hC hB Y (U := U) (S := S) hred n)
  obtain ⟨G⟩ := (J).nonempty_tensorMultiplicityCohomologyEquiv (U := U) (D := S) hred n
  exact ⟨F.symm.trans G⟩

end ClassicalFPP.ProperThetaStableParabolic
