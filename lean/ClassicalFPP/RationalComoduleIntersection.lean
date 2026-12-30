import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalComoduleProduct

/-! Intersections of rational subrepresentations over a field. -/

noncomputable section

namespace ClassicalFPP.RationalComodule

variable {A V : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ A V)

/-- The intersection of two rational subrepresentations, including the
action of every disconnected component. -/
def intersection
    (S T : letI := c; TauCeti.Subcomodule ℂ A V) :
    letI := c; TauCeti.Subcomodule ℂ A V := by
  letI := c
  letI := quotient S
  letI := quotient T
  letI := product (quotient S) (quotient T)
  exact kernel (productLift (quotient S) (quotient T)
    (quotientMap S) (quotientMap T))

theorem mem_intersection
    (S T : letI := c; TauCeti.Subcomodule ℂ A V) (v : V) :
    letI := c; v ∈ intersection c S T ↔ v ∈ S ∧ v ∈ T := by
  letI := c
  change ((S.carrier.mkQ v), (T.carrier.mkQ v)) = 0 ↔ _
  rw [Prod.mk_eq_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The intersection of a finite list of rational subrepresentations. -/
def listIntersection {ι : Type*}
    (S : ι → (letI := c; TauCeti.Subcomodule ℂ A V))
    (is : List ι) :
    letI := c; TauCeti.Subcomodule ℂ A V := by
  letI := c
  exact is.foldr (fun i T ↦ intersection c (S i) T) ⊤

theorem mem_listIntersection {ι : Type*}
    (S : ι → (letI := c; TauCeti.Subcomodule ℂ A V))
    (is : List ι) (v : V) :
    letI := c; v ∈ listIntersection c S is ↔ ∀ i ∈ is, v ∈ S i := by
  letI := c
  induction is with
  | nil => simp [listIntersection]
  | cons i is ih =>
      change v ∈ intersection c (S i) (listIntersection c S is) ↔ _
      change (v ∈ listIntersection c S is ↔ ∀ k ∈ is, v ∈ S k) at ih
      rw [mem_intersection, ih]
      simp only [List.mem_cons]
      constructor
      · intro h k hk
        rcases hk with rfl | hk
        · exact h.1
        · exact h.2 k hk
      · intro h
        exact ⟨h i (Or.inl rfl), fun k hk ↦ h k (Or.inr hk)⟩

end ClassicalFPP.RationalComodule
