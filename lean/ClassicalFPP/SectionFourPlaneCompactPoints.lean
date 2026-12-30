import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.SectionFourCentralOrdinaryExtremalCoordinate
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Finite compact multiplicities from the simultaneous eigenvalues
of finitely many points of the complexified compact group. -/

noncomputable section
open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

/-- A basis separated by the simultaneous eigenvalues of a finite family
of points has finite compact multiplicities. -/
theorem compactAdmissible_of_diagonal_points
    {B g I J : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] {X : Representations.{0} P} [Fintype I]
    (b : Basis J ℂ X.V) (w : I → J → ℂ)
    (hw : ∀ u z, (∀ i, w i u = w i z) → u = z)
    (hp : ∀ i, ∃ x : B →ₐ[ℂ] ℂ, ∀ u, atPoint x X.coaction (b u) = w i u • b u) :
    X.CompactAdmissible := by
  choose x hx using hp
  intro V _ _ _ c
  let _ := c
  let _ := X.coaction
  let A (i : I) : Module.End ℂ V := atPoint (x i) c
  let Adual (i : I) : Module.End ℂ (Module.Dual ℂ V) := (A i).dualMap
  let S := {u : J | ∀ i, (Adual i).HasEigenvalue (w i u)}
  let e : S → ∀ i, (Adual i).Eigenvalues := fun u i ↦ ⟨w i u.val, u.property i⟩
  have he : Function.Injective e := by
    intro u z h
    exact Subtype.ext (hw _ _ fun i ↦ congrArg Subtype.val (congrFun h i))
  let _ : Finite S := Finite.of_injective e he
  let _ := Fintype.ofFinite S
  let L := TauCeti.Comodule.Hom ℂ B V X.V
  let coord (f : L) (u : J) := (b.coord u).comp f.toLinearMap
  have hs (f : L) (u) (h : coord f u ≠ 0) : u ∈ S := by
    intro i
    have hc : (b.coord u).comp (atPoint (x i) X.coaction) = w i u • b.coord u := by
      apply b.ext
      intro t
      change b.coord u (atPoint (x i) X.coaction (b t)) = _
      rw [hx, map_smul]
      by_cases ht : t = u
      · subst t
        rfl
      · simp [Basis.coord_apply, ht]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := coord f u)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, h⟩
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun hc (f v)
    exact (congrArg (b.coord u) (atPoint_natural (x i) f.toLinearMap f.map_coact v).symm).trans hv
  let inj : L →ₗ[ℂ] (S → Module.Dual ℂ V) :=
    { toFun := fun f u ↦ coord f u.val
      map_add' := fun f h ↦ funext fun u ↦ LinearMap.ext fun v ↦ map_add (b.coord u.val) (f v) (h v)
      map_smul' := fun a f ↦ funext fun u ↦ LinearMap.ext fun v ↦ map_smul (b.coord u.val) a (f v) }
  apply Module.Finite.of_injective inj
  intro f h eq
  apply TauCeti.Comodule.Hom.ext
  intro v
  apply b.repr.injective
  ext u
  change coord f u v = coord h u v
  by_cases hu : u ∈ S
  · exact LinearMap.congr_fun (congrFun eq ⟨u, hu⟩) v
  · have hf : coord f u = 0 := Classical.byContradiction fun hn ↦ hu (hs f u hn)
    have hh : coord h u = 0 := Classical.byContradiction fun hn ↦ hu (hs h u hn)
    rw [hf, hh]


open RealPlane
variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt

set_option maxHeartbeats 560000 in
/-- Admissibility for the actual degree-two discrete planes and arbitrary
line signs, including after an identification of the compact groups. -/
theorem mixedPlaneCoefficient_compactAdmissible
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P' : GKCoordinates B g} [P'.Presentation] {X : Representations.{0} P'}
    (E : Z.V ≃ₗ[ℂ] X.V)
    (hE : ∀ p : O →ₐ[ℂ] ℂ, ∃ x : B →ₐ[ℂ] ℂ, ∀ z,
      E (atPoint p Z.coaction z) = atPoint x X.coaction (E z)) : X.CompactAdmissible := by
  let d (u : Bool × ℕ) : ℤ := if u.1 then (2 + 2 * u.2 : ℤ) else -(2 + 2 * u.2 : ℤ)
  let w (i : Fin s) (u : Fin s → Bool × ℕ) := (2 : ℂ) ^ d (u i)
  have hw : ∀ u z, (∀ i, w i u = w i z) → u = z := by
    intro u z h
    funext i
    have hp : (2 : ℝ) ^ d (u i) = (2 : ℝ) ^ d (z i) := by
      simpa only [w, norm_zpow, Complex.norm_ofNat] using congrArg norm (h i)
    have hv := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hp
    apply Prod.ext <;> cases hu : (u i).1 <;> cases hz : (z i).1 <;>
      simp only [d, hu, hz, Bool.false_eq_true, if_false, if_true] at hv ⊢ <;> omega
  refine compactAdmissible_of_diagonal_points (X := X) (R.basis.map E) w hw ?_
  intro k
  have hdiag : ∃ x : O →ₐ[ℂ] ℂ, ∀ u : Fin s → Bool × ℕ,
      atPoint x Z.coaction (R.basis u) = w k u • R.basis u := by
    let z (i : Fin s) := centralOrdinarySinglePlaneDiagonal i k
    obtain ⟨x, hγ, hℓ, hx⟩ :=
      centralOrdinaryInducing_exists_monomialPoint hs S R z (fun _ ↦ false) (fun _ ↦ 1)
        (fun _ ↦ one_pow 2)
    refine ⟨x, ?_⟩
    intro u
    rw [hx]
    simp only [Bool.false_eq_true, if_false, Finset.prod_const_one, one_mul, Prod.mk.eta]
    have hi (i : Fin s) (hi : i ≠ k) :
        (if (u i).1 then ((z i : ℂˣ) : ℂ) else ↑((z i)⁻¹)) ^ (2 + 2 * (u i).2) = 1 := by
      have hz : z i = 1 := if_neg hi
      cases (u i).1 <;> simp [hz]
    rw [Finset.prod_eq_single k (fun i _ hi' ↦ hi i hi') (by simp)]
    have hz : z k = Units.mk0 2 (by norm_num : (2 : ℂ) ≠ 0) := if_pos rfl
    unfold w d
    cases (u k).1 <;> simp [hz, ← zpow_natCast]

  obtain ⟨p, hp⟩ := hdiag
  obtain ⟨x, hx⟩ := hE p
  refine ⟨x, fun u ↦ ?_⟩
  rw [Basis.map_apply, ← hx, hp, map_smul]

end ClassicalFPP.SectionFour
