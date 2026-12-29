import SharedGK.Modules.Basic
import SharedGK.HeckeAlgebras.HeckeCoordinates
import SharedGK.HeckeAlgebras.HeckeEquations
import SharedGK.Modules.CoactionMaps
import ClassicalFPP.BalancedTensorAdjunction

/-! Convolution on the given joint actions, with recovery from local identities. -/

noncomputable section
set_option quotPrecheck false
open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP ClassicalFPP.ABPTV
open ClassicalFPP.PairHecke
open scoped TensorProduct

namespace Langlands.HarishChandra.GK
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] (H : HarishChandraPair K g)

local notation "D" => blocks H
local instance ambientIndices : DecidableEq (D).Index := (D).decidable
local notation "P" => standard H
local notation "hP" => (standardPresentation H).preservesBracket

/-- The algebra of the pair, obtained by identifying the infinitesimal operators. -/
abbrev heckeAlgebra := PairHecke.algebra (D).summand (D).internal (D).finite P hP

/-- A finite sum of compact isotypic projections. -/
def compactIdempotent (t : Finset (D).Index) : heckeAlgebra H :=
  tensorQuotient (D).summand (D).internal (D).finite P hP
    (1 ⊗ₜ[ℂ] CompactHecke.localUnit (D).summand (D).internal t)

theorem idempotent_left (k : heckeAlgebra H) :
    ∃ s, ∀ t, s ⊆ t → compactIdempotent H t * k = k :=
  exists_left_localUnit (D).summand (D).internal (D).finite P hP k

variable {H}

/-- Convolution on the coefficient map of the compact action, followed by the
enveloping operator of the Lie algebra action. -/
def heckeAction (X : GK.{0} H) : heckeAlgebra H →ₙₐ[ℂ] Module.End ℂ X.V :=
  Raw.action (D).summand (D).internal (D).finite hP X.lieAction X.coaction X.coaction_equations

theorem heckeAction_local (X : GK.{0} H) (v : X.V) :
    ∃ s, ∀ t, s ⊆ t → X.heckeAction (compactIdempotent H t) v = v :=
  Raw.exists_localUnit_pairAction (D).summand (D).internal (D).finite hP
    X.lieAction X.coaction X.coaction_equations v

theorem hecke_intertwines {X Y : GK.{0} H} (f : X ⟶ Y) (k : heckeAlgebra H) (v : X.V) :
    linear f (X.heckeAction k v) = Y.heckeAction k (linear f v) :=
  Raw.action_intertwines (D).summand (D).internal (D).finite hP
    X.lieAction X.coaction X.coaction_equations (linear f) ⟨lie f, (X.coaction_map f).symm⟩ k v

/-- The Hecke intertwining relations recover both intertwining relations of a joint map. -/
def ofHeckeLinear {X Y : GK.{0} H} (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ k v, f (X.heckeAction k v) = Y.heckeAction k (f v)) : X ⟶ Y :=
  let a := (Raw.action_intertwines_iff (D).summand (D).internal (D).finite hP
    X.lieAction X.coaction X.coaction_equations Y.lieAction Y.coaction Y.coaction_equations f).mp hf
  ofLinear f ((colinear (X := X) (Y := Y) f).mp a.2.symm) a.1

set_option maxHeartbeats 430000 in
def heckeHomEquiv (X Y : GK.{0} H)
    (a : heckeAlgebra H →ₙₐ[ℂ] Module.End ℂ X.V)
    (b : heckeAlgebra H →ₙₐ[ℂ] Module.End ℂ Y.V)
    (ha : X.heckeAction = a) (hb : Y.heckeAction = b) :
    (X ⟶ Y) ≃ BalancedTensor.intertwiners a b where
  toFun f := ⟨linear f, by subst a b; exact hecke_intertwines f⟩
  invFun f := ofHeckeLinear (X := X) (Y := Y) f.1 (by subst a b; exact f.2)
  left_inv _ := hom_ext rfl
  right_inv _ := Subtype.ext rfl

variable (H) {V : Type} [AddCommGroup V] [Module ℂ V]
  (a : heckeAlgebra H →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ v, ∃ s, ∀ t, s ⊆ t → a (compactIdempotent H t) v = v)

/-- Recover both operators directly on the given locally unital vector space. -/
abbrev ofHeckeAction : GK.{0} H :=
  ofCoaction (H := H) (compactCoaction (D).summand (D).internal (D).finite P hP a ha)
    (recoveredLieAction (D).summand (D).internal (D).finite P hP a ha)
    (recovered_equations (D).summand (D).internal (D).finite P hP a ha)

private theorem heckeAction_ofCoaction (c : TauCeti.Comodule ℂ H.group.Coord V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hc : (coordinates H).Equations c σ) :
    (ofCoaction (H := H) c σ hc).heckeAction =
      Raw.action (D).summand (D).internal (D).finite hP σ c hc := by
  have same (d : TauCeti.Comodule ℂ H.group.Coord V) (hd : (coordinates H).Equations d σ)
      (e : d = c) :
      Raw.action (D).summand (D).internal (D).finite hP σ d hd =
        Raw.action (D).summand (D).internal (D).finite hP σ c hc := by
    subst d
    rfl
  exact same _ (ofCoaction (H := H) c σ hc).coaction_equations (coaction_ofCoaction _ _ _)

theorem heckeAction_ofHeckeAction : (ofHeckeAction H a ha).heckeAction = a :=
  (heckeAction_ofCoaction H _ _ (recovered_equations (D).summand (D).internal (D).finite P hP a ha)).trans
    (Raw.recovered_action (D).summand (D).internal (D).finite hP a ha)

end Langlands.HarishChandra.GK
