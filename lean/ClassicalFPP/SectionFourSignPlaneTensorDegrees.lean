import ClassicalFPP.OrdinaryDiscretePlaneTensor
import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourPlaneOriginalReflection

/-! Circle weights in the tensor realization of the prescribed discrete planes. -/

noncomputable section

open Module
open scoped Classical TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {χ : GroupLike ℂ B}

/-- On the discrete-plane tensor basis a family of circle generators
acts with the sum of the individual circle weights. -/
theorem cartan_basis {k : I → ℕ} (R : DiscretePlaneTensorRealization X k plane compact χ)
    (Z : g) (c : I → ℂ) (h : ∀ i, plane i Z = c i • planeH) (u : I → Bool × ℕ) :
    X.action Z (R.basis u) =
      (∑ i, c i * planeDiscreteWeight (k i) (u i).1 (u i).2) • R.basis u := by
  rw [R.lie, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, map_smul, LinearMap.smul_apply, planeDiscreteLieAction_H, planeDiscreteH_basis,
    map_smul, map_smul, smul_smul]
  congr 1
  simp [planeDiscreteBasis, Finsupp.linearCombination_single, Function.update_eq_self]

/-- The Cartan weight multiplication formula on each coordinate of an
arbitrary vector in the prescribed tensor realization. -/
theorem cartan_coord {k : I → ℕ} (R : DiscretePlaneTensorRealization X k plane compact χ)
    (Z : g) (c : I → ℂ) (h : ∀ i, plane i Z = c i • planeH)
    (u : I → Bool × ℕ) (v : X.V) :
    R.basis.coord u (X.action Z v) =
      (∑ i, c i * planeDiscreteWeight (k i) (u i).1 (u i).2) * R.basis.coord u v := by
  let d := fun w : I → Bool × ℕ ↦ ∑ i, c i * planeDiscreteWeight (k i) (w i).1 (w i).2
  have he : (R.basis.coord u).comp (X.action Z) = d u • R.basis.coord u := by
    apply R.basis.ext
    intro w
    change R.basis.coord u (X.action Z (R.basis w)) = d u • R.basis.coord u (R.basis w)
    rw [R.cartan_basis Z c h, map_smul]
    by_cases hw : w = u
    · subst w
      rfl
    · simp [Basis.coord_apply, hw]
  exact LinearMap.congr_fun he v

/-- A simultaneous weight vector of degrees of absolute value at most
two is supported on the basis vectors whose every degree is extremal. -/
theorem degree_two_support
    (R : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (Z : I → g) (hZ : ∀ i j, plane j (Z i) = if i = j then planeH else 0)
    (v : X.V) (d : I → ℤ) (hd : ∀ i, |d i| ≤ 2)
    (hv : ∀ i, X.action (Z i) v = (d i : ℂ) • v)
    (u : I → Bool × ℕ) (hu : R.basis.coord u v ≠ 0) :
    ∀ i, (u i).2 = 0 ∧ d i = if (u i).1 then 2 else -2 := by
  intro i
  let c : I → ℂ := fun j ↦ if i = j then 1 else 0
  have h (j : I) : plane j (Z i) = c j • planeH := by
    rw [hZ]
    by_cases hij : i = j <;> simp [c, hij]
  have hc : (∑ j, c j * planeDiscreteWeight 2 (u j).1 (u j).2) =
      planeDiscreteWeight 2 (u i).1 (u i).2 := by
    rw [Finset.sum_eq_single i]
    · simp [c]
    · intro j _ hj
      simp [c, Ne.symm hj]
    · simp
  have he := R.cartan_coord (Z i) c h u v
  rw [hv i, hc, map_smul, smul_eq_mul] at he
  have hw := mul_right_cancel₀ hu he.symm
  obtain ⟨hl, hh⟩ := abs_le.mp (hd i)
  cases hs : (u i).1
  · have hw' : -(2 + 2 * ((u i).2 : ℤ)) = d i := by
      exact_mod_cast (show -((2 : ℂ) + 2 * ((u i).2 : ℂ)) = (d i : ℂ) from by
        simpa [planeDiscreteWeight, hs] using hw)
    have hd' : d i = -2 := by omega
    exact ⟨by omega, by simpa [hs] using hd'⟩
  · have hw' : 2 + 2 * ((u i).2 : ℤ) = d i := by
      exact_mod_cast (show (2 : ℂ) + 2 * ((u i).2 : ℂ) = (d i : ℂ) from by
        simpa [planeDiscreteWeight, hs] using hw)
    have hd' : d i = 2 := by omega
    exact ⟨by omega, by simpa [hs] using hd'⟩

/-- For each choice of the signs of the extremal degrees, the joint
weight space in the prescribed tensor realization is a single line. -/
theorem degree_two_weight_vector_eq_smul
    (R : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (Z : I → g) (hZ : ∀ i j, plane j (Z i) = if i = j then planeH else 0)
    (v : X.V) (s : I → Bool)
    (hv : ∀ i, X.action (Z i) v = (if s i then (2 : ℂ) else -2) • v) :
    let u := fun i ↦ (s i, (0 : ℕ))
    v = R.basis.coord u v • R.basis u := by
  intro u
  let d : I → ℤ := fun i ↦ if s i then 2 else -2
  have hd (i : I) : |d i| ≤ 2 := by cases hs : s i <;> norm_num [d, hs]
  have ha (i : I) : X.action (Z i) v = (d i : ℂ) • v := by
    cases hs : s i <;> simpa [d, hs] using hv i
  have huniq (w : I → Bool × ℕ) (hw : R.basis.coord w v ≠ 0) : w = u := by
    funext i
    obtain ⟨hn, ht⟩ := R.degree_two_support Z hZ v d hd ha w hw i
    have hs : (w i).1 = s i := by
      cases h₁ : (w i).1 <;> cases h₂ : s i <;> simp [d, h₁, h₂] at ht ⊢
    exact Prod.ext hs hn
  apply R.basis.repr.injective
  ext w
  change R.basis.coord w v = R.basis.coord w (R.basis.coord u v • R.basis u)
  rw [map_smul]
  by_cases hw : w = u
  · subst w
    simp [Basis.coord_apply]
  · have hz : R.basis.coord w v = 0 := by
      by_contra hne
      exact hw (huniq w hne)
    rw [hz]
    simp [Basis.coord_apply, Ne.symm hw]

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

namespace ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates

open SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {O g Q : Type u} [CommRing O] [HopfAlgebra ℝ O]
    [LieRing g] [LieAlgebra ℂ g] [DecidableEq Q]
    {F : Q → Type u} [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
    {P : GKCoordinates (ℂ ⊗[ℝ] O) g} [P.Presentation]

/-- In the original Levi coordinates each plane circle generator has a
lift supported on that plane alone. -/
theorem exists_plane_circle_generators (C : LinearLeviCoordinates F P) :
    ∃ Z : LinearLeviPlaneIndices F → g,
      ∀ i j, plane F P C j (Z i) = if i = j then planeH else 0 := by
  let e (i : LinearLeviPlaneIndices F) := Matrix.reindexLieEquiv (C.planeIndex i).symm (R := ℂ)
  refine ⟨fun i ↦ C.lieEquiv.symm (Pi.single i.val ((e i).symm planeH.val)), ?_⟩
  intro i j
  change planeTracelessProjection (e j ((C.lieEquiv (C.lieEquiv.symm
    (Pi.single i.val ((e i).symm planeH.val)))) j.val)) = _
  rw [C.lieEquiv.apply_symm_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, Pi.single_eq_same, (e i).apply_symm_apply, planeTracelessProjection_val]
  · have hj : j.val ≠ i.val := fun hji ↦ h (Subtype.ext hji.symm)
    rw [if_neg h, Pi.single_eq_of_ne hj, map_zero, map_zero]

end ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates
