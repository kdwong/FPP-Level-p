import ClassicalFPP.PairComplex
import ClassicalFPP.PairCohomology
import ClassicalFPP.HarishChandraSubquotients
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Linear

noncomputable section

open CategoryTheory

namespace ClassicalFPP.Representations

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

attribute [local instance 100] LieRing.ofAssociativeRing

instance forgetLinear_preservesHomology : (forgetLinear (P := P)).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact (shortComplex_exact_iff_range S).mp hS

/-- Enveloping multiplication is natural on the vector spaces underlying joint modules. -/
def forgetLinearEnvelopingAction (a : UniversalEnvelopingAlgebra ℂ g) :
    (forgetLinear (P := P)) ⟶ (forgetLinear (P := P)) where
  app X := ModuleCat.ofHom ((UniversalEnvelopingAlgebra.lift ℂ X.action) a)
  naturality X Y f := by
    let _ := X.envelopingModule
    let _ := Y.envelopingModule
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact ((envelopingLinearMap (morphism_intertwines f)).map_smul a v).symm

namespace Cochain

variable (J : Cochain.{u} P)

/-- The complex of vector spaces underlying a cochain complex of joint modules. -/
abbrev underlyingComplex : CochainComplex (ModuleCat.{u} ℂ) ℕ :=
  ((forgetLinear (P := P)).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.toCategorical

/-- The induced endomorphism of the underlying complex for an enveloping element. -/
def underlyingEnvelopingEnd (a : UniversalEnvelopingAlgebra ℂ g) :
    J.underlyingComplex ⟶ J.underlyingComplex :=
  (NatTrans.mapHomologicalComplex (forgetLinearEnvelopingAction (P := P) a)
    (ComplexShape.up ℕ)).app J.toCategorical

/-- A scalar action on the homology of the underlying complex agrees with the
enveloping-algebra action on the cocycle quotient as a joint module. -/
theorem cohomology_enveloping_eq_smul_of_homologyMap (a : UniversalEnvelopingAlgebra ℂ g)
    (n : ℕ) (c : ℂ)
    (h : HomologicalComplex.homologyMap (J.underlyingEnvelopingEnd a) n =
      c • 𝟙 (J.underlyingComplex.homology n)) (v : (J.cohomology n).V) :
    (UniversalEnvelopingAlgebra.lift ℂ (J.cohomology n).action) a v = c • v := by
  let τ := forgetLinearEnvelopingAction (P := P) a
  let S := J.toCategorical.sc n
  have hs : ShortComplex.homologyMap (S.mapNatTrans τ) = c • 𝟙 (S.map forgetLinear).homology := h
  have hc := NatTrans.app_homology τ S
  rw [hs, ← Category.assoc, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Iso.inv_hom_id] at hc
  have hc' : τ.app (J.toCategorical.homology n) =
      c • 𝟙 ((forgetLinear (P := P)).obj (J.toCategorical.homology n)) := hc
  obtain ⟨e⟩ := J.nonempty_iso_of_isCohomology (J.isCohomology_cohomology n)
  let m := (forgetLinear.mapIso e).hom
  have hm : τ.app (J.cohomology n) = c • 𝟙 _ := by
    apply (cancel_mono m).mp
    rw [Linear.smul_comp, Category.id_comp]
    have he := τ.naturality e.hom
    change m ≫ τ.app (J.toCategorical.homology n) = τ.app (J.cohomology n) ≫ m at he
    calc
      τ.app (J.cohomology n) ≫ m = m ≫ τ.app (J.toCategorical.homology n) := he.symm
      _ = m ≫ (c • 𝟙 ((forgetLinear (P := P)).obj (J.toCategorical.homology n))) :=
        congrArg (m ≫ ·) hc'
      _ = c • m := by rw [Linear.comp_smul, Category.comp_id]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hm) v

end Cochain
end ClassicalFPP.Representations
