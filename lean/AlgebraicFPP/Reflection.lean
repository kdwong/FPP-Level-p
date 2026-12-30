import AlgebraicFPP.JointNormalization

/-! An outer automorphism negating the invariant form. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)
  (D : CompactWeightData P)

theorem reflected_isotypic (r : R.K →* R.K) (A : X.obj.V →ₗ[ℂ] X.obj.V)
    (hr : ∀ k v, A (X.obj.compactAction (r k) v) = X.obj.compactAction k (A v))
    {δ θ : CompactType A₀}
    (e : Representation.Equiv (R.action θ.action) ((R.action δ.action).comp r)) :
    ∀ v ∈ isotypic (R.action δ.action) X.obj.compactAction,
      A v ∈ isotypic (R.action θ.action) X.obj.compactAction := by
  rintro _ ⟨t,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | tmul f v =>
    obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective v
    let g := A.comp (f.toLinearMap.comp e.toLinearEquiv.toLinearMap)
    have hg (k : R.K) : g.comp (R.action θ.action k) = (X.obj.compactAction k).comp g := by
      apply LinearMap.ext
      intro u
      have h₁ : e (R.action θ.action k u) = R.action δ.action (r k) (e u) :=
        LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' k) u
      change A (f (e (R.action θ.action k u))) = X.obj.compactAction k (A (f (e u)))
      rw [h₁,f.isIntertwining,hr]
    let G : (R.action θ.action).IntertwiningMap X.obj.compactAction := ⟨g,hg⟩
    exact ⟨G ⊗ₜ[ℂ] w,rfl⟩

theorem lowest_subspace {δ : CompactType A₀} (h : D.IsLowestJoint R X.obj.toJointRepresentation δ) :
    isotypic (R.action δ.action) X.obj.compactAction ≤ firstLevel R D X := by
  unfold firstLevel
  exact le_iSup_of_le δ (le_iSup_of_le ⟨δ,h,Or.inl rfl⟩ le_rfl)

theorem reflected_indefinite (K : CompactRealization A₀)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H)
    (r : R.K →* R.K) (A : X.obj.V →ₗ[ℂ] X.obj.V)
    (hr : ∀ k v, A (X.obj.compactAction (r k) v) = X.obj.compactAction k (A v))
    (hs : ∀ v, (H (A v) (A v)).re = -(H v v).re)
    {δ θ : CompactType A₀}
    (hδ : D.IsLowestJoint R X.obj.toJointRepresentation δ)
    (hθ : D.IsLowestJoint R X.obj.toJointRepresentation θ)
    (e : Representation.Equiv (R.action θ.action) ((R.action δ.action).comp r)) :
    IndefiniteOn H (firstLevel R D X) := by
  have h₀ := (D.lowest_joint_iff (R := R) (inCoordinates (P := P.pairCoordinates) R X) δ).mp hδ
  obtain ⟨G,_,he,v,hv,hp⟩ := joint_normalization R X H K hH δ h₀.1
  rw [← inCoordinates_isotypic] at hv
  have hs' : (G (A v) (A v)).re = -(G v v).re := by
    rcases he with rfl|rfl
    · exact hs v
    simp only [LinearMap.neg_apply,Complex.neg_re,hs v]
  apply indefinite_of_normalized he
  exact ⟨v,lowest_subspace R X D hδ hv,A v,
    lowest_subspace R X D hθ (reflected_isotypic R X r A hr e v hv),hp,
    hs'.trans_lt (neg_lt_zero.mpr hp)⟩

end ClassicalFPP.ABPTV
