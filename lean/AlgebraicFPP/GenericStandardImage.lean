import SharedGK.Modules.Basic
import AlgebraicFPP.GenericConstituent
import AlgebraicFPP.DeformationRank
import AlgebraicFPP.DeformationOrderedOperator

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
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- In (5) the image theorem is required only in the ordered standard
module. Its compact multiplicities are the multiplicities of J in the
original order, even if the change of order has a pole at the parameter. -/
theorem generic_standard_image
    (S : Ray → ClassicalFPP.Representations.{0} P)
    (J : Ray → HC.{0} R.pair)
    (hs : ∀ t, Simple (J t)) (hsub : ∀ t, GK.IsSubquotient (J t).obj (S t))
    (μ τ : CompactType A₀)
    (ho : ∀ t, μ.Occurs (inCoordinates R (J t)).coaction)
    (hm : ∀ t, Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (S t).coaction)) = 1)
    (S₁ S₂ : Ray → ClassicalFPP.Representations.{0} P) (op : ∀ t, S₁ t ⟶ S₂ t)
    (hirr : ∀ t, Simple (Representations.intertwinerImage (op t)))
    (hn : ∀ t, letI := μ.action
               letI := (S₁ t).coaction
               ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) (u : Fin μ.dim → ℂ),
                 Representations.linearMap (op t) (i u) ≠ 0)
    (hc : ∀ t, GenericOrder (S t) (S₁ t)) (t : Ray) :
    Module.finrank ℂ (IntertwiningMap (R.action τ.action) (J t).obj.compactAction) =
      Module.finrank ℂ (Representations.compactMultiplicityMap K.complexPoints (krep τ.action)
        (op t)).range := by
  have hq (v : Ray) := GenericOrder.selected K μ (hc v) (J v) (hs v) (hsub v) (ho v) (hm v)
  obtain ⟨e⟩ := selected_operator_multiplicity K J μ τ S₁ S₂ J op hs (fun v ↦ (hq v).1)
    ho (fun v ↦ (hq v).2) hirr hn (fun _ ↦ rfl) t
  obtain ⟨b⟩ := multiplicity_at_compact_points K (J t) τ
  exact (b.trans e).finrank_eq

end ClassicalFPP.SectionThree
