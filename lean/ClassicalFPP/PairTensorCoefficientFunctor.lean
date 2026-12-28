import ClassicalFPP.PairTensorCoherence
import ClassicalFPP.PairTensorCoinvariantAdjunction
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u
variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)

/-- Tensoring on the left by a fixed algebraic joint module, using the
established coefficient morphisms on the right factor. -/
def tensorLeft (K : Representations.{u} P) : Representations.{u} P ⥤ Representations.{u} P where
  obj T := tensorProduct K T hB
  map a := tensorRightFactorMap hB K a
  map_id T := hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  map_comp a b := hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

instance tensorLeft_additive (K : Representations.{u} P) : (tensorLeft hB K).Additive where
  map_add := by
    intro T U a b
    apply hom_ext
    apply TensorProduct.ext'
    intro k t
    change k ⊗ₜ[ℂ] linearMap (a + b) t =
      k ⊗ₜ[ℂ] linearMap a t + k ⊗ₜ[ℂ] linearMap b t
    simp only [linearMap_add, LinearMap.add_apply, TensorProduct.tmul_add]

/-- The actual tensor commutativity isomorphism is natural in the variable
coefficient and identifies the two tensor functors. -/
def tensorLeftRightIso (K : Representations.{u} P) :
    tensorLeft hB K ≅ tensorRight K hB :=
  NatIso.ofComponents (fun T ↦ tensorCommIso hB K T)
    (fun a ↦ hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))

instance tensorLeft_preservesHomology (K : Representations.{u} P) :
    (tensorLeft hB K).PreservesHomology where
  preservesKernels _ _ a := by
    letI := Functor.PreservesHomology.preservesKernel (tensorRight K hB) a
    exact preservesLimit_of_natIso _ (tensorLeftRightIso hB K).symm
  preservesCokernels _ _ a := by
    letI := Functor.PreservesHomology.preservesCokernel (tensorRight K hB) a
    exact preservesColimit_of_natIso _ (tensorLeftRightIso hB K).symm

/-- The coefficient functor of an actual fixed tensor complex, with the
existing natural coefficient maps in every degree. -/
def tensorCoefficientComplexFunctor (K : ChainComplex (Representations.{u} P) ℕ) :
    Representations.{u} P ⥤ ChainComplex (Representations.{u} P) ℕ where
  obj T := ((tensorRight T hB).mapHomologicalComplex (.down ℕ)).obj K
  map a := (NatTrans.mapHomologicalComplex (tensorRightFactorNatTrans hB a) (.down ℕ)).app K
  map_id T := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  map_comp a b := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

instance tensorCoefficientComplexFunctor_additive
    (K : ChainComplex (Representations.{u} P) ℕ) :
    (tensorCoefficientComplexFunctor hB K).Additive where
  map_add := by
    intro T U a b
    apply HomologicalComplex.hom_ext
    intro n
    exact (tensorLeft hB (K.X n)).map_add (f := a) (g := b)

/-- Tensoring the entire fixed complex with an arbitrary coefficient short
exact sequence gives the actual short exact sequence of tensor complexes. -/
theorem tensorCoefficientComplexFunctor_map_shortExact
    (K : ChainComplex (Representations.{u} P) ℕ)
    (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact) :
    (S.map (tensorCoefficientComplexFunctor hB K)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := tensorLeft hB (K.X n)
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  change (S.map F).ShortExact
  exact hS.map_of_exact F

end ClassicalFPP.Representations
