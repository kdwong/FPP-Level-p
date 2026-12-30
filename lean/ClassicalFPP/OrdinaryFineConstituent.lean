import ClassicalFPP.RationalCofreeInclusion
import ClassicalFPP.OrdinaryFineWeightSpace
import ClassicalFPP.PairSubquotients
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-! Fine constituents of nonzero rational Cartan weight spaces. -/

noncomputable section
open LieAlgebra TauCeti.Subcomodule

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.OrdinaryInduction

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (X : Representations.{u} P)
  (hfixed : ∀ H : g, P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : A))
  (weight : Module.Dual ℂ g)

private theorem atom_simple
    (S : letI := X.coaction; TauCeti.Subcomodule ℂ A X.V)
    (hS : letI := X.coaction; IsAtom S) :
    letI := X.coaction; letI := S.instComodule;
    Nontrivial S ∧ ∀ T : TauCeti.Subcomodule ℂ A S, T = ⊥ ∨ T = ⊤ := by
  letI := X.coaction
  letI := S.instComodule
  obtain ⟨v, hv, hv0⟩ := ne_bot_iff.mp hS.1
  haveI : Nontrivial S := nontrivial_of_ne ⟨v, hv⟩ 0
    (fun h ↦ hv0 (congrArg Subtype.val h))
  refine ⟨inferInstance, ?_⟩
  intro T
  have hle : T.map S.subtype ≤ S := map_le_iff.mpr (fun x _ ↦ x.property)
  rcases hS.le_iff.mp hle with hb | ht
  · left
    apply TauCeti.Subcomodule.ext
    intro x
    constructor
    · intro hx
      have hy := mem_map_of_mem S.subtype hx
      rw [hb, mem_bot] at hy
      exact mem_bot.mpr (Subtype.ext hy)
    · intro hx
      exact (mem_bot.mp hx) ▸ T.carrier.zero_mem
  · right
    apply TauCeti.Subcomodule.ext
    intro x
    constructor
    · intro _
      exact mem_top x
    · intro _
      have hy : S.subtype x ∈ T.map S.subtype := by
        rw [ht]
        exact x.property
      obtain ⟨y, hy, hxy⟩ := mem_map.mp hy
      exact (Subtype.ext hxy) ▸ hy

/-- Every nonzero full weight space contains a finite irreducible fine
subrepresentation. Its inclusion retains the original rational coaction. -/
theorem exists_fine_constituent_of_weightSpace
    (hnonzero : letI := X.coaction;
      fixedActionWeightSpace X hfixed weight ≠ ⊥) :
    ∃ γ : Representations.{u} P, IsFineAt γ weight ∧
      ∃ f : γ.V →ₗ[ℂ] X.V, f ≠ 0 ∧ γ.Intertwines X f := by
  letI := X.coaction
  let W := fixedActionWeightSpace X hfixed weight
  obtain ⟨S, hS, hle⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le W).resolve_left hnonzero
  have hsimple := atom_simple X S hS
  letI : Module.Finite ℂ S := finite_of_isAtom hS
  let M : X.StableSubmodule :=
    ⟨S, by
      intro H v hv
      have hw := (mem_fixedActionWeightSpace X hfixed weight v).mp (hle hv) H
      rw [hw]
      exact S.carrier.smul_mem _ hv⟩
  let γ := M.asGK
  have hγ : IsFineAt γ weight := by
    refine ⟨?_, ?_, ?_⟩
    · change Module.Finite ℂ S
      infer_instance
    · change JointlySimple γ.coaction γ.action
      have hc : γ.coaction = S.instComodule := by
        unfold γ Representations.StableSubmodule.asGK
        exact Representations.ofStableSubcomodule_coaction _ _ _ _ _
      rw [hc]
      refine ⟨?_, ?_⟩
      · change Nontrivial S
        exact hsimple.1
      intro T _
      exact hsimple.2 T
    · intro H v
      apply Subtype.ext
      exact (mem_fixedActionWeightSpace X hfixed weight v.val).mp
        (hle v.property) H
  refine ⟨γ, hγ, M.inclusion, ?_, M.inclusion_intertwines⟩
  letI : Nontrivial S := hsimple.1
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  intro hz
  apply hv
  apply Subtype.ext
  have he := LinearMap.congr_fun hz v
  exact he

end ClassicalFPP.OrdinaryInduction
