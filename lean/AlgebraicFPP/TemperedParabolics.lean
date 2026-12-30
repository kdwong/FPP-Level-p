import SharedGK.Modules.Basic
import AlgebraicFPP.TemperedIdentification
import AlgebraicFPP.TemperedOrder
import AlgebraicFPP.OrdinaryFibreIdentities

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [R₀ : L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "par" => T.parabolicData.parabolic
open CategoryTheory.Limits

open ClassicalFPP.Representations

/-- A multiplicity-one summand is intrinsic under a change of realization
of the inducing representation. The two induction functors need agree
only on occurrence of the given compact type. -/
theorem identify_tempered_summands
    (F G : ClassicalFPP.Representations.{0} L ⥤ ClassicalFPP.Representations.{0} P)
    (δ : CompactType A₀)
    (ho : ∀ M, δ.Occurs (F.obj M).coaction ↔ δ.Occurs (G.obj M).coaction)
    {X Y U V : ClassicalFPP.Representations.{0} L} (e : X ≅ Y)
    (i : U ⟶ X) (p : X ⟶ U) (j : V ⟶ Y) (q : Y ⟶ V)
    (hi : i ≫ p = 𝟙 U) (hj : j ≫ q = 𝟙 V)
    (hu : U.IsIrreducible) (hv : V.IsIrreducible)
    (hf : δ.Occurs (F.obj U).coaction ∧
      ∀ (W : ClassicalFPP.Representations.{0} L) (a : W ⟶ X),
        W.IsIrreducible → δ.Occurs (F.obj W).coaction → a ≫ p ≫ i = a)
    (hg : δ.Occurs (G.obj V).coaction ∧
      ∀ (W : ClassicalFPP.Representations.{0} L) (a : W ⟶ Y),
        W.IsIrreducible → δ.Occurs (G.obj W).coaction → a ≫ q ≫ j = a) :
    ∃! u : U ≅ V, u.hom ≫ j = i ≫ e.hom :=
  selected_summand_equiv i p j q hi hj e
    (hg.2 U (i ≫ e.hom) hu ((ho U).mp hf.1))
    (hf.2 V (j ≫ e.inv) hv ((ho V).mpr hg.1))

end ClassicalFPP.SectionThree
