import AlgebraicFPP.CharacterSubmodule
import AlgebraicFPP.CharacterSimple

/-! A simple subquotient through a specified multiplicity-one character, without a finite generation assumption on the induced module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{0} P)
variable (χ : K → ℂ) (u : X.V) (hu : ∀ k, X.compactAction k u = χ k • u)
  (ha : P.group.FiniteMultiplicities X.compactAction)

local notation "S" => cyclicHC X χ u hu ha
local notation "w" => characterVector X χ u hu
local notation "i" => (GK.inclusion (X := X) (characterSpan X χ u hu))

/-- For an admissible module, the character line determines a cyclic
Harish-Chandra submodule and a simple quotient of that submodule.
Every maximal submodule of the cyclic module is the kernel displayed here. -/
theorem character_simple_subquotient (hu₀ : u ≠ 0)
    (hline : ∀ y, (∀ k, X.compactAction k y = χ k • y) → ∃ z : ℂ, y = z • u) :
    ∃ (J : HC.{0} P) (q : S ⟶ J), Simple J ∧ Function.Surjective (GK.linear q.hom) ∧
      GK.linear q.hom w ≠ 0 ∧
      (∀ k, J.obj.compactAction k (GK.linear q.hom w) = χ k • GK.linear q.hom w) ∧
      (∀ M : Submodule (jointActionAlgebra (S).obj.compactAction (S).obj.lieAction) (S).obj.V,
        IsCoatom M → M.restrictScalars ℂ = LinearMap.ker (GK.linear q.hom)) ∧
      J.obj.IsSubquotient X := by
  let f := GK.linear (i)
  have hinj : Function.Injective f := fun _ _ e ↦ Subtype.ext e
  have hw : f w = u := rfl
  have hn : w ≠ 0 := by
    intro h
    exact hu₀ (by rw [← hw,h,map_zero])
  have he (k : K) : (S).obj.compactAction k w = χ k • w := by
    apply hinj
    exact (GK.group (i) k w).trans ((hu k).trans (map_smul f (χ k) w).symm)
  have hl (v : (S).obj.V) (hv : ∀ k, (S).obj.compactAction k v = χ k • v) :
      ∃ z : ℂ, v = z • w := by
    obtain ⟨z,hz⟩ := hline (f v) (fun k ↦ ((GK.group (i) k v).symm.trans
      ((congrArg f (hv k)).trans (map_smul f (χ k) v))))
    exact ⟨z,hinj (hz.trans (map_smul f z w).symm)⟩
  obtain ⟨J,q,hJ,hq,h₀,hχ,hm⟩ := character_simple_quotient (S) χ w hn he hl
    (characterSpan_cyclic X χ u hu)
  exact ⟨J,q,hJ,hq,h₀,hχ,hm,(S).obj,(i),q.hom,GK.mono_of_injective (i) hinj,
    GK.epi_of_surjective q.hom hq⟩

end ClassicalFPP.ABPTV
