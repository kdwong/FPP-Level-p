import ClassicalFPP.OrdinaryFineFixedAction
import ClassicalFPP.RationalComoduleIntersection

/-! Full weight spaces for a finite-dimensional fixed Cartan Lie algebra. -/

noncomputable section
open LieAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.OrdinaryInduction

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (X : Representations P)
  (hfixed : ∀ H : g, P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : A))
  (weight : Module.Dual ℂ g)

/-- The rational subrepresentation on which the whole fixed Cartan acts
through the prescribed differential. -/
def fixedActionWeightSpace :
    letI := X.coaction; TauCeti.Subcomodule ℂ A X.V := by
  letI := X.coaction
  let B := Module.finBasis ℂ g
  exact RationalComodule.listIntersection X.coaction
    (fun i : Fin (Module.finrank ℂ g) ↦
      fixedActionEigenspace X (B i) (hfixed (B i)) (weight (B i)))
    Finset.univ.toList

theorem mem_fixedActionWeightSpace (v : X.V) :
    letI := X.coaction;
    v ∈ fixedActionWeightSpace X hfixed weight ↔
      ∀ H : g, X.action H v = weight H • v := by
  letI := X.coaction
  let B := Module.finBasis ℂ g
  have hmem : v ∈ fixedActionWeightSpace X hfixed weight ↔
      ∀ i : Fin (Module.finrank ℂ g),
        X.action (B i) v = weight (B i) • v := by
    change v ∈ RationalComodule.listIntersection X.coaction
      (fun i : Fin (Module.finrank ℂ g) ↦
        fixedActionEigenspace X (B i) (hfixed (B i)) (weight (B i)))
        Finset.univ.toList ↔ _
    rw [RationalComodule.mem_listIntersection]
    constructor
    · intro h i
      exact (mem_fixedActionEigenspace X (B i) (hfixed (B i)) (weight (B i)) v).mp
        (h i (Finset.mem_toList.mpr (Finset.mem_univ i)))
    · intro h i hi
      exact (mem_fixedActionEigenspace X (B i) (hfixed (B i)) (weight (B i)) v).mpr (h i)
  rw [hmem]
  constructor
  · intro h
    let F : g →ₗ[ℂ] X.V :=
      { toFun := fun H ↦ X.action H v
        map_add' := fun H J ↦ LinearMap.congr_fun (map_add X.action H J) v
        map_smul' := fun z H ↦ LinearMap.congr_fun (map_smul X.action z H) v }
    let W : g →ₗ[ℂ] X.V :=
      { toFun := fun H ↦ weight H • v
        map_add' := by intro H J; simp only [map_add, add_smul]
        map_smul' := by intro z H; simp [map_smul, mul_smul] }
    have he : F = W := by
      apply B.ext
      intro i
      exact h i
    intro H
    exact LinearMap.congr_fun he H
  · intro h i
    exact h (B i)

end ClassicalFPP.OrdinaryInduction
