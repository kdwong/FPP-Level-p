import SharedGK.Modules.Basic
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.TensorRepresentationInterchange
import ClassicalFPP.PairCategory
import AlgebraicFPP.TemperedCompactLine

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

variable (K : CompactRealization A₀) (X Y : ClassicalFPP.Representations.{0} P)
open ClassicalFPP.Representations

/-- The same compact types occur in equivalent compact realizations. -/
theorem compact_occurs_of_fibre_equiv (δ : CompactType A₀)
    (e : Representation.Equiv ((pointRepresentation X.coaction).comp K.complexPoints)
      ((pointRepresentation Y.coaction).comp K.complexPoints)) :
    δ.Occurs X.coaction ↔ δ.Occurs Y.coaction :=
  (compactType_occurs_iff_point_occurs K.complexPoints K.separating δ X.coaction).trans
    (Iff.trans ⟨occurs_target_equiv e,occurs_target_equiv e.symm⟩
      (compactType_occurs_iff_point_occurs K.complexPoints K.separating δ Y.coaction).symm)

/-- Evaluation on a compact orbit commutes with an intertwiner whenever
evaluation at the identity does. -/
theorem map_compact_translate {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (p : X.V →ₗ[ℂ] U) (q : Y.V →ₗ[ℂ] V)
    (i : U →ₗ[ℂ] V) (f : X ⟶ Y)
    (h : q.comp (linearMap f) = i.comp p) (k : K.K) (x : X.V) :
    q (atPoint (K.complexPoints k).ofConv Y.coaction (linearMap f x)) =
      i (p (atPoint (K.complexPoints k).ofConv X.coaction x)) :=
  (congrArg q (atPoint_natural (K.complexPoints k).ofConv (linearMap f)
    (morphism_intertwines f).2.symm x)).trans
      (LinearMap.congr_fun h (atPoint (K.complexPoints k).ofConv X.coaction x))

end ClassicalFPP.SectionThree
