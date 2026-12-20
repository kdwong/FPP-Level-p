import ClassicalFPP.SectionFourTrivialEndAlgebraicTransition

noncomputable section

open Matrix Representation
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I] (i : I)

section Fibre

variable {K C H S W : Type*} [Group K] [Group C]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup S] [Module ℂ S] [AddCommGroup W] [Module ℂ W]
    (r : C →* K) (ρ : Representation ℂ C H) (π : Representation ℂ K S)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (ω : Representation ℂ K W)

/-- The active-line reflection forces the inducing evaluation to
factor through the active axis of the first factor. -/
theorem endTensor_evaluation_axis
    (ε : IntertwiningMap (π.comp r) ρ)
    (s : C) (a b : ℂ) (hab : a ≠ b)
    (hs : ∀ v, v i = 0 → τ₁ (r s) v = a • v)
    (hω : ∀ w, ω (r s) w = w)
    (hρ : ∀ h : H, ρ s h = b • h)
    (f : (τ₁.tprod ω).IntertwiningMap π) :
    ∃ g : W →ₗ[ℂ] H, ∀ u w, ε (f (u ⊗ₜ[ℂ] w)) = u i • g w := by
  let f₀ : IntertwiningMap ((τ₁.tprod ω).comp r) (π.comp r) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (r k)⟩
  let F := ε.comp f₀
  let g : W →ₗ[ℂ] H := (TensorProduct.curry F.toLinearMap) (Pi.single i 1)
  have hzero (u : I → ℂ) (w : W) (hu : u i = 0) : F (u ⊗ₜ[ℂ] w) = 0 := by
    have h := F.isIntertwining _ _ s (u ⊗ₜ[ℂ] w)
    change F (τ₁ (r s) u ⊗ₜ[ℂ] ω (r s) w) = ρ s (F (u ⊗ₜ[ℂ] w)) at h
    rw [hs u hu, hω, ← TensorProduct.smul_tmul', map_smul, hρ] at h
    have h' : (a - b) • F (u ⊗ₜ[ℂ] w) = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)
  refine ⟨g,fun u w ↦ ?_⟩
  have h := hzero (u - u i • Pi.single i 1) w (by simp)
  rw [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_sub, map_smul] at h
  exact sub_eq_zero.mp h

/-- A target fibre map on a tensor product of a raised end type and
another compact type lifts to the lower end type with the same
linear map on the other factor. -/
theorem endSourceTensorLift_of_compactReciprocity
    (ε : IntertwiningMap (π.comp r) ρ)
    (hFrob : ∀ g : IntertwiningMap ((τ₀.tprod ω).comp r) ρ,
      ∃ L : (τ₀.tprod ω).IntertwiningMap π, ε.toLinearMap.comp L.toLinearMap = g.toLinearMap)
    (s : C) (a b : ℂ) (hab : a ≠ b)
    (hs : ∀ v, v i = 0 → τ₁ (r s) v = a • v)
    (hω : ∀ w, ω (r s) w = w)
    (hρ : ∀ h : H, ρ s h = b • h)
    (haxis : ∀ k v, (τ₀ (r k) v) i = (τ₁ (r k) v) i)
    (f : (τ₁.tprod ω).IntertwiningMap π) :
    ∃ (L : (τ₀.tprod ω).IntertwiningMap π) (g : W →ₗ[ℂ] H),
      (∀ u w, ε (L (u ⊗ₜ[ℂ] w)) = u i • g w) ∧
      ∀ u w, ε (f (u ⊗ₜ[ℂ] w)) = u i • g w := by
  let f₀ : IntertwiningMap ((τ₁.tprod ω).comp r) (π.comp r) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (r k)⟩
  let F := ε.comp f₀
  obtain ⟨g,hf⟩ := endTensor_evaluation_axis i r ρ π τ₁ ω ε s a b hab hs hω hρ f
  let F₀ : IntertwiningMap ((τ₀.tprod ω).comp r) ρ :=
    ⟨F.toLinearMap, fun k ↦ by
      apply TensorProduct.ext'
      intro u w
      have h := F.isIntertwining _ _ k (u ⊗ₜ[ℂ] w)
      change F (τ₁ (r k) u ⊗ₜ[ℂ] ω (r k) w) = ρ k (F (u ⊗ₜ[ℂ] w)) at h
      change F (τ₀ (r k) u ⊗ₜ[ℂ] ω (r k) w) = ρ k (F (u ⊗ₜ[ℂ] w))
      rw [← h]
      change ε (f (τ₀ (r k) u ⊗ₜ[ℂ] ω (r k) w)) = ε (f (τ₁ (r k) u ⊗ₜ[ℂ] ω (r k) w))
      rw [hf, hf, haxis]⟩
  obtain ⟨L,hL⟩ := hFrob F₀
  exact ⟨L,g,fun u w ↦ (DFunLike.congr_fun hL (u ⊗ₜ[ℂ] w)).trans (hf u w),hf⟩

end Fibre

section Transition

variable {K S T H W : Type*} [Group K] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup H] [Module ℂ H] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ K S) (π' : Representation ℂ K T)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (ω : Representation ℂ K W)
    (ρ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (Γ' : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : S →ₗ[ℂ] H) (ε' : T →ₗ[ℂ] H) (A : π.IntertwiningMap π')

/-- The normalized end transition acts injectively on the complete
multiplicity of the raised end type tensored with any other compact type.
Only the end root directions enter the comparison of the inducing
evaluations. -/
theorem endWall_raised_tensor_multiplicity_injective
    (G H' : K → Matrix I I ℂ) (hGH : ∀ g, G g * H' g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ Fintype.card I • ((H' g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ Fintype.card I • (G g *ᵥ w))
    (hΓ : ∀ g (B : ClassicalFPP.SectionFour.symmetricMatrices I) (z : S),
      π g (Γ (upperRightSymmetricLieMap B) z) = Γ (upperRightSymmetricLieMap
      (ClassicalFPP.SectionFour.symmetricCongruence (G g) B)) (π g z))
    (hsep : ∀ z z' : S, (∀ g, ε (π g z) = ε (π g z')) → z = z')
    (x : ℂ)
    (hP : ∀ (Y : endLineStabilizer i) (z : S), ε (Γ ⟨Y.val,Y.property.1⟩ z) =
      endNormalizedInducingAction i ρ x Y (ε z))
    (hP' : ∀ (Y : endLineStabilizer i) (z : T), ε' (Γ' ⟨Y.val,Y.property.1⟩ z) =
      endNormalizedInducingAction i ρ (-x) Y (ε' z))
    (hK : ∀ (L : (τ₀.tprod ω).IntertwiningMap π) (M : Matrix I I ℂ) u w,
      Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (L (u ⊗ₜ[ℂ] w)) =
        L (determinantDualAction (Fintype.card I : ℂ) M u ⊗ₜ[ℂ] w))
    (hK' : ∀ (L : (τ₀.tprod ω).IntertwiningMap π') (M : Matrix I I ℂ) u w,
      Γ' ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (L (u ⊗ₜ[ℂ] w)) =
        L (determinantDualAction (Fintype.card I : ℂ) M u ⊗ₜ[ℂ] w))
    (hNorm : ∀ L : (τ₀.tprod ω).IntertwiningMap π,
      ε'.comp (A.comp L).toLinearMap = ε.comp L.toLinearMap)
    (sign : ℂ) (hsign : sign ≠ 0)
    (hExchange : ∀ (B : ClassicalFPP.SectionFour.symmetricMatrices I) (z : S),
      A (Γ (upperRightSymmetricLieMap B) z) = sign • Γ' (upperRightSymmetricLieMap B) (A z))
    (hLift : ∀ f : (τ₁.tprod ω).IntertwiningMap π,
      ∃ (L : (τ₀.tprod ω).IntertwiningMap π) (g : W →ₗ[ℂ] H),
        (∀ u w, ε (L (u ⊗ₜ[ℂ] w)) = u i • g w) ∧
        ∀ u w, ε (f (u ⊗ₜ[ℂ] w)) = u i • g w)
    (hnum : -x + (Fintype.card I : ℂ) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp (τ₁.tprod ω) π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨L,g,hL,hfEval⟩ := hLift f
  let T₀ : W →ₗ[ℂ] ((I → ℂ) →ₗ[ℂ] S) := (TensorProduct.curry L.toLinearMap).flip
  let T₁ : W →ₗ[ℂ] ((I → ℂ) →ₗ[ℂ] T) := (TensorProduct.curry (A.comp L).toLinearMap).flip
  let Q := upperRightSymmetricAction Γ
  let Q' := upperRightSymmetricAction Γ'
  let raise : W →ₗ[ℂ] ((I → ℂ) →ₗ[ℂ] S) :=
    { toFun := fun w ↦ raisedSymmetricLinearMap Q (T₀ w)
      map_add' := by
        intro w w'
        apply LinearMap.ext
        intro u
        change raisedSymmetricVector Q (T₀ (w + w')) u =
          raisedSymmetricVector Q (T₀ w) u + raisedSymmetricVector Q (T₀ w') u
        simp only [raisedSymmetricVector, map_add, LinearMap.add_apply,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro u
        change raisedSymmetricVector Q (T₀ (c • w)) u = c • raisedSymmetricVector Q (T₀ w) u
        simp only [raisedSymmetricVector, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, Finset.smul_sum] }
  let J := TensorProduct.lift raise.flip
  have hJ (u : I → ℂ) (w : W) : J (u ⊗ₜ[ℂ] w) = endTargetAmbientAction Γ (T₀ w) u :=
    (endTargetAmbientAction_eq_raisedSymmetric Γ (T₀ w) u).symm
  have hJI : ∀ k z, π k (J z) = J ((τ₁.tprod ω) k z) := by
    intro k z
    have hmap : (π k).comp J = J.comp ((τ₁.tprod ω) k) := by
      apply TensorProduct.ext'
      intro u w
      change π k (raisedSymmetricVector Q (T₀ w) u) =
        raisedSymmetricVector Q (T₀ (ω k w)) (τ₁ k u)
      apply raisedSymmetricVector_algebraic_covariant_at (Fintype.card I)
        π τ₀ τ₁ G H' hGH hSource hTarget Q (T₀ w) (T₀ (ω k w)) hΓ k _ u
      intro z
      exact (L.isIntertwining _ _ k (z ⊗ₜ[ℂ] w)).symm
    exact DFunLike.congr_fun hmap z
  have hLo (w : W) : ε.comp (T₀ w) = endSourceEvaluation i (g w) :=
    LinearMap.ext fun u ↦ hL u w
  have hLo' (w : W) : ε'.comp (T₁ w) = endSourceEvaluation i (g w) := by
    apply LinearMap.ext
    intro u
    exact (DFunLike.congr_fun (hNorm L) (u ⊗ₜ[ℂ] w)).trans (hL u w)
  let c := x + (Fintype.card I : ℂ)
  have heval : ε.comp J = c • (ε.comp f.toLinearMap) := by
    apply TensorProduct.ext'
    intro u w
    change ε (J (u ⊗ₜ[ℂ] w)) = c • ε (f (u ⊗ₜ[ℂ] w))
    rw [hJ, symplectic_end_transition i ρ Γ ε (T₀ w) x (g w) hP
      (fun M u ↦ hK L M u w) (hLo w), hfEval, smul_smul]
  have hEq (z : (I → ℂ) ⊗[ℂ] W) : J z = c • f z := by
    apply hsep
    intro k
    rw [hJI, map_smul, ← f.isIntertwining, map_smul]
    exact DFunLike.congr_fun heval ((τ₁.tprod ω) k z)
  have hAJ (u : I → ℂ) (w : W) :
      A (J (u ⊗ₜ[ℂ] w)) = sign • endTargetAmbientAction Γ' (T₁ w) u := by
    rw [hJ]
    unfold endTargetAmbientAction
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hExchange (endTargetSymmetricMatrix u j) (T₀ w (Pi.single j 1))
  have hg (w : W) : g w = 0 := by
    let u : I → ℂ := Pi.single i 1
    have hzero : A (J (u ⊗ₜ[ℂ] w)) = 0 := by
      rw [hEq, map_smul, show A (f (u ⊗ₜ[ℂ] w)) = 0 from DFunLike.congr_fun hf _,
        smul_zero]
    have hn := congrArg ε' (hAJ u w)
    rw [hzero, map_zero, map_smul, symplectic_end_transition i ρ Γ' ε' (T₁ w)
      (-x) (g w) hP' (fun M u ↦ hK' (A.comp L) M u w) (hLo' w)] at hn
    have hn' : sign • ((-x + (Fintype.card I : ℂ)) • g w) = 0 := by simpa [u] using hn.symm
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hn').resolve_left hsign)).resolve_left hnum
  have heval' : ε.comp f.toLinearMap = 0 := by
    apply TensorProduct.ext'
    intro u w
    change ε (f (u ⊗ₜ[ℂ] w)) = 0
    rw [hfEval, hg, smul_zero]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change f z = 0
  apply hsep
  intro k
  rw [map_zero, map_zero, ← f.isIntertwining]
  exact DFunLike.congr_fun heval' ((τ₁.tprod ω) k z)

end Transition

section TargetEvaluation

variable {K I T H U : Type*} [Group K] [Fintype I] [DecidableEq I]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup U] [Module ℂ U] {i : I}

/-- Correction of the target evaluation from the turn on the active
line to the turn on the full end block. The residual compact element
acts on the evaluating line by the scalar `c`. -/
theorem endWall_correctedTargetEvaluation
    (π : Representation ℂ K T) (δ : Representation ℂ K U) (q : K)
    (Γ Γline : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : T →ₗ[ℂ] H)
    (ρ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x c : ℂ) (hc : c ≠ 0)
    (hturn : ∀ (Y : endLineStabilizer i) z,
      π q (Γ ⟨Y.val,Y.property.1⟩ z) = Γline ⟨Y.val,Y.property.1⟩ (π q z))
    (hline : ∀ (Y : endLineStabilizer i) z,
      ε (Γline ⟨Y.val,Y.property.1⟩ z) = endNormalizedInducingAction i ρ x Y (ε z))
    (hscalar : ∀ L : δ.IntertwiningMap π, ∀ u, ε (L (δ q u)) = c • ε (L u)) :
    let ev := c⁻¹ • ε.comp (π q)
    (∀ (Y : endLineStabilizer i) z,
      ev (Γ ⟨Y.val,Y.property.1⟩ z) = endNormalizedInducingAction i ρ x Y (ev z)) ∧
    (∀ L : δ.IntertwiningMap π, ev.comp L.toLinearMap = ε.comp L.toLinearMap) := by
  dsimp only
  constructor
  · intro Y z
    simp only [LinearMap.smul_apply, LinearMap.comp_apply]
    rw [hturn, hline, map_smul]
  · intro L
    ext u
    change c⁻¹ • ε (π q (L u)) = ε (L u)
    rw [← L.isIntertwining, hscalar, smul_smul, inv_mul_cancel₀ hc, one_smul]

end TargetEvaluation

/-- A normalized comparison acts injectively on the compact
multiplicity used for its normalization. This applies to the lower
degree of both the end and plane transitions. -/
theorem normalizedMultiplicity_injective
    {K U S T H : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup H] [Module ℂ H]
    (τ : Representation ℂ K U) (π : Representation ℂ K S)
    (π' : Representation ℂ K T) (A : π.IntertwiningMap π')
    (ε : S →ₗ[ℂ] H) (ε' : T →ₗ[ℂ] H)
    (hsep : ∀ v : S, (∀ k, ε (π k v) = 0) → v = 0)
    (hNorm : ∀ L : τ.IntertwiningMap π, ε'.comp (A.comp L).toLinearMap = ε.comp L.toLinearMap) :
    Function.Injective (IntertwiningMap.llcomp τ π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro L hL
  ext u
  apply hsep
  intro k
  change ε (π k (L u)) = 0
  rw [← L.isIntertwining]
  have h := DFunLike.congr_fun (hNorm L) (τ k u)
  change ε' (A (L (τ k u))) = ε (L (τ k u)) at h
  rw [show A (L (τ k u)) = 0 from DFunLike.congr_fun hL _, map_zero] at h
  exact h.symm

end ClassicalFPP.SplitSymplecticEnd
