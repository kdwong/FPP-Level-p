import ClassicalFPP.UnitaryPairProjection
import ClassicalFPP.PairIrreducibleSubquotientOfVector

/-! Finite sums of irreducible summands containing prescribed vectors. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

open private actionInvariant StableSubmodule.actionInvariant_carrier
  from ClassicalFPP.PairIrreducibleSubquotientOfVector

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations.{0} P}
local notation "HomK" => TauCeti.Comodule.Hom ℂ A

/-- A finite set of vectors on which every endomorphism is determined
suffices for finite dimensionality of the commuting algebra. -/
theorem finite_endomorphisms_of_values (hX : X.CompactAdmissible)
    {n : ℕ} (x : Fin n → X.V)
    (hx : ∀ f : X ⟶ X, (∀ i, linearMap f (x i) = 0) → f = 0) :
    FiniteDimensional ℂ (X ⟶ X) := by
  classical
  let _ := X.coaction
  choose V hV hmem using fun i ↦ TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) (x i)
  let _ (i : Fin n) : FiniteDimensional ℂ (V i) := hV i
  let _ (i : Fin n) : Module.Finite ℂ (HomK (V i) X.V) := hX (V i) (V i).instComodule
  let r : (X ⟶ X) →ₗ[ℂ] (∀ i, HomK (V i) X.V) :=
    { toFun := fun f i ↦ (toComoduleHom (morphism_intertwines f)).comp (V i).subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : IsNoetherian ℂ (∀ i, HomK (V i) X.V) := by
    obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' ℂ (∀ i, HomK (V i) X.V)
    exact isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr hf)
  apply Module.Finite.of_injective r
  intro f g he
  apply sub_eq_zero.mp
  apply hx
  intro i
  have eq : linearMap f (x i) = linearMap g (x i) :=
    DFunLike.congr_fun (congrFun he i) ⟨x i, hmem i⟩
  change linearMap f (x i) - linearMap g (x i) = 0
  exact sub_eq_zero.mpr eq

/-- Every finite family of vectors belongs to a direct summand which
is a finite sum of irreducibles. -/
def LocallyFiniteSum (X : Representations.{0} P) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X.V),
    ∃ (Y : Representations.{0} P) (i : Y ⟶ X) (p : X ⟶ Y),
      i ≫ p = 𝟙 Y ∧ Y.HasFiniteIrreducibleSum ∧
      ∀ j, linearMap (p ≫ i) (x j) = x j

/-- Generate a joint submodule by the prescribed finite family. Its
endomorphisms are determined on this family. Compact admissibility makes
the endomorphism space finite-dimensional, and orthogonal projection
splits every submodule. -/
theorem locallyFiniteSum_of_unitary (hA : AlgebraicPointsSeparate A)
    {γ : PairConjugation P} (hu : X.IsUnitarizable γ) (ha : X.CompactAdmissible) :
    X.LocallyFiniteSum := by
  classical
  intro n x
  let _ := X.coaction
  let F : Set (Submodule ℂ X.V) := {S | actionInvariant X S ∧ ∀ j, x j ∈ S}
  let C := sInf F
  have hx (j) : x j ∈ C := Submodule.mem_sInf.mpr fun S hS ↦ hS.2 j
  have hC : actionInvariant X C := by
    constructor
    · intro Z v hv
      exact Submodule.mem_sInf.mpr fun S hS ↦ hS.1.1 Z v (Submodule.mem_sInf.mp hv S hS)
    · intro a v hv
      exact Submodule.mem_sInf.mpr fun S hS ↦ hS.1.2 a v (Submodule.mem_sInf.mp hv S hS)
  let N : X.StableSubmodule :=
    ⟨subcomoduleOfAlgebraicPoints hA X.coaction C hC.2, hC.1⟩
  let i : N.asGK ⟶ X := ofMap N.inclusion N.inclusion_intertwines
  let v (j : Fin n) : N.asGK.V := ⟨x j, hx j⟩
  have hi : Function.Injective (linearMap i) := Subtype.val_injective
  have hN := ha.of_injective i hi
  obtain ⟨p, hip⟩ := exists_orthogonal_retraction i hi hA hu hN
  have hpi (u : N.asGK.V) : linearMap p (linearMap i u) = u :=
    LinearMap.congr_fun (congrArg linearMap hip) u
  have hpx (j) : linearMap p (x j) = v j := hpi (v j)
  refine ⟨N.asGK, i, p, hip, ?_, fun j ↦ congrArg (linearMap i) (hpx j)⟩
  have hf : FiniteDimensional ℂ (N.asGK ⟶ N.asGK) := by
    apply finite_endomorphisms_of_values hN v
    intro f h
    let R := linearKernel (p ≫ f)
    have hr (j) : x j ∈ R.carrier.toSubmodule := by
      change linearMap f (linearMap p (x j)) = 0
      rw [hpx, h]
    have he : C ≤ R.carrier.toSubmodule :=
      sInf_le (show R.carrier.toSubmodule ∈ F from ⟨StableSubmodule.actionInvariant_carrier R, hr⟩)
    apply hom_ext
    rw [linearMap_zero]
    apply LinearMap.ext
    intro u
    have hfu : linearMap f (linearMap p (linearMap i u)) = 0 := he u.property
    rwa [hpi] at hfu
  apply finite_sum_of_retractions hf
  intro W j hj
  obtain ⟨r, hr⟩ := exists_orthogonal_retraction (j ≫ i) (hi.comp hj)
    hA hu (hN.of_injective j hj)
  exact ⟨i ≫ r, (Category.assoc j i r).symm.trans hr⟩

end ClassicalFPP.Representations
