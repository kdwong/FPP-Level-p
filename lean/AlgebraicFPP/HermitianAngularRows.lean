import SharedGK.Modules.Basic
import AlgebraicFPP.AngularCharacterLists

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine


/-- Inducing factors indexed by the angular or sign character. For
each nonempty block the exponents are listed in decreasing order and
the spherical module is Hermitian. The comparison is made before any
choice of a permutation of the entire infinitesimal character. -/
def HasAngularFactors {I L : Type} (a : I → L) (kind : L → FactorKind)
    (u : I → ℝ) (C : Set.range a → Factor → Prop) : Prop :=
  ∀ k : Set.range a, ∃ (n : ℕ) (e : Fin (n+1) ≃ {i // a i = k.val})
      (ho : Antitone (fun j ↦ u (e j).val))
      (hJ : HasHermitianRow (kind k.val) (fun j ↦ u (e j).val)),
      C k ⟨kind k.val,n,fun j ↦ u (e j).val,ho,hJ.reversal ho⟩

/-- The indexing of equation (25) can be used simultaneously for the
infinitesimal character and for all the signature inequalities. -/
theorem HasAngularFactors.lists {I L J : Type} [Fintype I] {a : I → L}
    {kind : L → FactorKind} {u : I → ℝ} {C : Set.range a → Factor → Prop}
    {Λ t : J → ℝ} (h : HasAngularFactors a kind u C)
    (S : SymmetricExponents a u → AngularLists a u kind Λ t) :
    ∃ hsym : SymmetricExponents a u, ∀ k, C k ((S hsym).data.factor k) :=
  angular_character_lists C h S

end ClassicalFPP.SectionNine
