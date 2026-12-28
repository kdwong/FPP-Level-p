import ClassicalFPP.AlgebraicHermitianScalarUniqueness
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCAdmissibleSchur

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [DecidableEq ι]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

end ClassicalFPP.Representations

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (T : Representations.{u} P)
  (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.ABPTV

open Representations

universe u

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (X : Langlands.HarishChandra.HC.{u} ρX.pair)
  (γ : PairConjugation P.pairCoordinates)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hP : EnvelopingCoaction.PreservesBracket P.pairCoordinates.adjoint)

/-- On an irreducible admissible Harish–Chandra module, the algebraic
Hermitian-dual identification fixes the normalization of every invariant form. -/
theorem pair_forms_scalar_of_dualIso
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (H G : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm γ)
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ restrictedHermitianDual (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) γ hB hP)
    (he : e.hom = H.toDualMorphism hB hP)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm :=
  Representations.InvariantHermitianForm.scalar_of_dualIso (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) γ hB hP H G e he
    (fun f ↦ ABPTV.endomorphism_scalar X hX hB f) hH hG

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))

include hB hP D hD hDfin i₀ h₀ in
/-- Algebraic finite multiplicities and irreducibility imply one global real
normalization for invariant pair forms on the Harish–Chandra module. -/
theorem pair_forms_scalar_of_finiteMultiplicity
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (H G : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  letI : Nontrivial X.obj.V := hX.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  let ℓ := CompactHecke.localUnit D hD ({i₀} : Finset ι)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
      letI := c; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U X.obj.V) :=
    RationalComodule.finite_hom_finite_source (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      (ABPTV.admissible (P := P) ρX X) U c
  exact ABPTV.pair_forms_scalar_of_dualIso X γ hB hP hX H G
    (Representations.InvariantHermitianForm.dualIso_of_finiteMultiplicity
      (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) γ hB hP D hD hDfin i₀ h₀ H hH hfin) rfl hHne hG

end ClassicalFPP.ABPTV
