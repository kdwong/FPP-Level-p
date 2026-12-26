import ClassicalFPP.CartanRootHalfSumTransport
import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.SectionFourOriginalFullRho

/-! The type-C positive-root half-sum in arbitrary Cartan coordinates. -/

noncomputable section

set_option maxHeartbeats 400000
set_option autoImplicit false

open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators

namespace ClassicalFPP

private theorem coordinateRoots_map {I J V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : I → V) (c : J → W) (e : I ≃ J) (F : V →ₗ[ℂ] W)
    (hF : ∀ i, F (b i) = c (e i)) {x : V} (hx : x ∈ symplecticCoordinateRoots b) :
    F x ∈ symplecticCoordinateRoots c := by
  have hs (s : I ⊕ I) : F (signedCoordinateVector b s) =
      signedCoordinateVector c (Equiv.sumCongr e e s) := by
    cases s <;> simp [signedCoordinateVector, hF]
  obtain ⟨s, t, hst, rfl⟩ := hx
  exact ⟨Equiv.sumCongr e e s, Equiv.sumCongr e e t,
    (Equiv.sumCongr e e).injective.ne hst, by rw [map_sub, hs, hs]⟩

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- If the coordinate real parts are strictly decreasing and positive,
the half-sum of the type-C positive roots is `(n,n-1,...,1)`. -/
theorem symplectic_cartanRootHalfSum_ordered
    {I L : Type*} [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : Basis I ℂ (Module.Dual ℂ H))
    (hroots : Set.range (fun α : H.root ↦ α.val.toLinear) = symplecticCoordinateRoots b)
    {n : ℕ} (e : Fin n ≃ I) (T : H)
    (horder : StrictAnti (fun i : Fin n ↦ (b (e i) T).re))
    (hpos : ∀ i, 0 < (b i T).re) :
    cartanRootHalfSum H (fun α ↦ 0 < (α.val T).re) =
      ∑ i : Fin n, ((n : ℂ) - i.val) • b (e i) := by
  classical
  let J := originalNativeFullCartan n
  let c := originalNativeFullWeightBasis n
  let F := b.equiv c e.symm
  have hF (i : I) : F (b i) = c (e.symm i) := Basis.equiv_apply b i c e.symm
  have hG (j : Fin n) : F.symm (c j) = b (e j) := by
    apply F.injective
    rw [F.apply_symm_apply, hF, e.symm_apply_apply]
  have hJ : Set.range (fun α : J.root ↦ α.val.toLinear) = symplecticCoordinateRoots c :=
    originalNativeFull_rootSystem_range n
  have hf (α : H.root) : ∃ β : J.root, β.val.toLinear = F α.val.toLinear := by
    have hx : α.val.toLinear ∈ symplecticCoordinateRoots b := hroots ▸ ⟨α, rfl⟩
    have hy := coordinateRoots_map b c e.symm F.toLinearMap hF hx
    rw [← hJ] at hy
    exact hy
  have hg (β : J.root) : ∃ α : H.root, α.val.toLinear = F.symm β.val.toLinear := by
    have hy : β.val.toLinear ∈ symplecticCoordinateRoots c := hJ ▸ ⟨β, rfl⟩
    have hx := coordinateRoots_map c b e F.symm.toLinearMap hG hy
    rw [← hroots] at hx
    exact hx
  obtain ⟨r, hr⟩ := exists_rootEquiv_of_weightEquiv H J F hf hg
  let a : Fin n → ℝ := fun i ↦ (b (e i) T).re
  let S := originalNativeFullCartanParameter n a
  have hcoord (i : I) : (F (b i) S).re = (b i T).re := by
    rw [hF, originalNativeFullWeightBasis_eval,
      originalNativeFullCartanCoordinates_parameter]
    simp only [a, e.apply_symm_apply, Complex.ofReal_re]
  have hsigned (s : I ⊕ I) : (F (signedCoordinateVector b s) S).re =
      (signedCoordinateVector b s T).re := by
    cases s <;> simp only [signedCoordinateVector, Sum.elim_inl, Sum.elim_inr,
      map_neg, LinearMap.neg_apply, Complex.neg_re, hcoord]
  have heval (α : H.root) : (F α.val.toLinear S).re = (α.val T).re := by
    have hx : α.val.toLinear ∈ symplecticCoordinateRoots b := hroots ▸ ⟨α, rfl⟩
    obtain ⟨s, t, _, hα⟩ := hx
    change (F α.val.toLinear S).re = ((α.val.toLinear : Module.Dual ℂ H) T).re
    rw [hα, map_sub]
    simp only [LinearMap.sub_apply, Complex.sub_re, hsigned]
  have hvalue (α : H.root) : ((r α).val S).re = (α.val T).re := by
    calc
      _ = (F α.val.toLinear S).re := by
        simpa only [Weight.toLinear_apply] using
          congrArg Complex.re (LinearMap.congr_fun (hr α) S)
      _ = _ := heval α
  have hp : (fun α : H.root ↦ 0 < (α.val T).re) =
      (fun α : H.root ↦ 0 < ((r α).val S).re) := by
    funext α
    rw [hvalue]
  have hsum := cartanRootHalfSum_weightEquiv H J F r hr (fun β ↦ 0 < (β.val S).re)
  have htransport : F (cartanRootHalfSum H (fun α ↦ 0 < (α.val T).re)) =
      originalNativeFullRho n a := by
    exact (congrArg (fun P : H.root → Prop ↦ F (cartanRootHalfSum H P)) hp).trans hsum
  have hnative := originalNativeFullRho_ordered n a horder (fun i ↦ hpos (e i))
  have hc (i : Fin n) : originalFullCoordinate n i = c i := by
    ext Z
    exact (originalNativeFullWeightBasis_eval n i Z).symm
  apply F.injective
  rw [htransport, hnative, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hF, e.symm_apply_apply, hc]

end ClassicalFPP
