import ClassicalFPP.SplitSymplecticEndLieCovariance
import ClassicalFPP.SplitSymplecticEndMatrixCovariance
import ClassicalFPP.SplitSymplecticEndSignedCoefficient
import ClassicalFPP.SectionFourTrivialCompactTensorContraction

/-! Covariance of the end transition for the algebraic compact points. -/

noncomputable section

open Matrix Representation
open scoped Matrix BigOperators TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

private def endRaisedMap {S W : Type*} [AddCommMonoid S] [Module ℂ S]
    [AddCommMonoid W] [Module ℂ W]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] S →ₗ[ℂ] W)
    (T : (I → ℂ) →ₗ[ℂ] S) : (I → ℂ) →ₗ[ℂ] W :=
  ∑ j, (Q.flip (T (Pi.single j 1))).comp
    ({ toFun := fun v ↦ endTargetSymmetricMatrix v j
       map_add' := fun v w ↦ endTargetSymmetricMatrix_add v w j
       map_smul' := fun c v ↦ endTargetSymmetricMatrix_smul c v j } :
      (I → ℂ) →ₗ[ℂ] ClassicalFPP.SectionFour.symmetricMatrices I)

private theorem endRaisedMap_apply {S W : Type*} [AddCommMonoid S] [Module ℂ S]
    [AddCommMonoid W] [Module ℂ W]
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] S →ₗ[ℂ] W)
    (T : (I → ℂ) →ₗ[ℂ] S) (v : I → ℂ) :
    endRaisedMap Q T v = ∑ j, Q (endTargetSymmetricMatrix v j) (T (Pi.single j 1)) := by
  simp only [endRaisedMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

private theorem endRaisedMap_covariant_at
    {S W : Type*} [AddCommMonoid S] [Module ℂ S] [AddCommMonoid W] [Module ℂ W]
    {K : Type*} [Group K]
    (A : ℕ) (π : Representation ℂ K S) (π' : Representation ℂ K W)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (G H : K → Matrix I I ℂ)
    (hGH : ∀ g, G g * H g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ A • ((H g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ A • (G g *ᵥ w))
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] S →ₗ[ℂ] W)
    (T T' : (I → ℂ) →ₗ[ℂ] S)
    (hQ : ∀ g B s, π' g (Q B s) =
      Q (ClassicalFPP.SectionFour.symmetricCongruence (G g) B) (π g s))
    (g : K) (hT : ∀ w, π g (T w) = T' (τ₀ g w)) (v : I → ℂ) :
    π' g (endRaisedMap Q T v) = endRaisedMap Q T' (τ₁ g v) := by
  have hs (j : I) :
      π g (T (Pi.single j 1)) =
        (G g).det ^ A •
          ∑ a, (H g) j a • T' (Pi.single a 1) := by
    have hb : (H g).transpose *ᵥ Pi.single j (1 : ℂ) =
        ∑ a, (H g) j a • Pi.single a (1 : ℂ) := by
      rw [Matrix.mulVec_single_one]
      funext a
      simp [Matrix.col_apply, Matrix.transpose_apply, Pi.single_apply, smul_eq_mul]
    rw [hT, hSource, hb, map_smul, map_sum]
    simp only [map_smul]
  have hcore :
      π' g (endRaisedMap Q T v) =
        (G g).det ^ A • endRaisedMap Q T' ((G g) *ᵥ v) := by
    rw [endRaisedMap_apply, endRaisedMap_apply, map_sum]
    calc
      (∑ j, π' g (Q (endTargetSymmetricMatrix v j)
          (T (Pi.single j 1)))) =
          ∑ j, Q (ClassicalFPP.SectionFour.symmetricCongruence (G g)
            (endTargetSymmetricMatrix v j))
              (π g (T (Pi.single j 1))) := by
              apply Finset.sum_congr rfl
              intro j _
              exact hQ g _ _
      _ = ∑ j, (G g).det ^ A •
          ∑ a, (H g) j a •
            Q (ClassicalFPP.SectionFour.symmetricCongruence (G g)
              (endTargetSymmetricMatrix v j))
                (T' (Pi.single a 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hs, map_smul, map_sum]
            simp only [map_smul]
      _ = (G g).det ^ A •
          ∑ a, Q (endTargetSymmetricMatrix ((G g) *ᵥ v) a)
              (T' (Pi.single a 1)) := by
            rw [← Finset.smul_sum, Finset.sum_comm]
            apply congrArg ((G g).det ^ A • ·)
            apply Finset.sum_congr rfl
            intro a _
            let L := Q.flip (T' (Pi.single a 1))
            change (∑ j, (H g) j a •
              L (ClassicalFPP.SectionFour.symmetricCongruence (G g)
                (endTargetSymmetricMatrix v j))) =
              L (endTargetSymmetricMatrix ((G g) *ᵥ v) a)
            calc
              (∑ j, (H g) j a •
                L (ClassicalFPP.SectionFour.symmetricCongruence (G g)
                  (endTargetSymmetricMatrix v j))) =
                  L (∑ j, (H g) j a •
                    ClassicalFPP.SectionFour.symmetricCongruence (G g)
                      (endTargetSymmetricMatrix v j)) := by
                    rw [map_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [map_smul]
              _ = L (endTargetSymmetricMatrix ((G g) *ᵥ v) a) := by
                    apply congrArg L
                    apply Subtype.ext
                    simpa only [Submodule.coe_sum, Submodule.coe_smul,
                      ClassicalFPP.SectionFour.symmetricCongruence_val, endTargetSymmetricMatrix] using
                      endTargetMatrix_congruence (G g) (H g) (hGH g) v a
  rw [hTarget, map_smul]
  exact hcore

theorem raisedSymmetricVector_algebraic_covariant_at
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    {K : Type*} [Group K]
    (A : ℕ) (π : Representation ℂ K S)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (G H : K → Matrix I I ℂ)
    (hGH : ∀ g, G g * H g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ A • ((H g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ A • (G g *ᵥ w))
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T T' : (I → ℂ) →ₗ[ℂ] S)
    (hQ : ∀ g B s, π g (Q B s) =
      Q (ClassicalFPP.SectionFour.symmetricCongruence (G g) B) (π g s))
    (g : K) (hT : ∀ w, π g (T w) = T' (τ₀ g w)) (v : I → ℂ) :
    π g (raisedSymmetricVector Q T v) = raisedSymmetricVector Q T' (τ₁ g v) := by
  simpa only [endRaisedMap_apply, raisedSymmetricVector] using
    endRaisedMap_covariant_at A π π τ₀ τ₁ G H hGH hSource hTarget Q T T' hQ g hT v

theorem raisedSymmetricVector_algebraic_covariant
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    {K : Type*} [Group K]
    (A : ℕ) (π : Representation ℂ K S)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (G H : K → Matrix I I ℂ)
    (hGH : ∀ g, G g * H g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ A • ((H g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ A • (G g *ᵥ w))
    (Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (τ₀ g w))
    (hQ : ∀ g B s, π g (Q B s) =
      Q (ClassicalFPP.SectionFour.symmetricCongruence (G g) B) (π g s))
    (g : K) (v : I → ℂ) :
    π g (raisedSymmetricVector Q T v) =
      raisedSymmetricVector Q T (τ₁ g v) :=
  raisedSymmetricVector_algebraic_covariant_at A π τ₀ τ₁ G H hGH hSource hTarget Q T T hQ g (hT g) v

set_option backward.isDefEq.respectTransparency false in
/-- The lower end type is a quotient of the tensor of the raised end
type with the dual symmetric block. This realizes the lower type
inside the rational category whenever the raised type and symmetric
block are rational. -/
theorem endSource_compactTensorQuotient [Nonempty I]
    {K : Type*} [Group K] (A : ℕ)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) [IsIrreducible τ₀]
    (α : Representation ℂ K (ClassicalFPP.SectionFour.symmetricMatrices I))
    (G H : K → Matrix I I ℂ) (hGH : ∀ g, G g * H g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ A • ((H g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ A • (G g *ᵥ w))
    (hα : ∀ g B, α g B = ClassicalFPP.SectionFour.symmetricCongruence (G g) B) :
    ∃ B : (α.dual.tprod τ₁).IntertwiningMap τ₀, Function.Surjective B := by
  classical
  let Q : ClassicalFPP.SectionFour.symmetricMatrices I →ₗ[ℂ] (I → ℂ) →ₗ[ℂ]
      ClassicalFPP.SectionFour.symmetricMatrices I ⊗[ℂ] (I → ℂ) := TensorProduct.mk ℂ _ _
  let J : τ₁.IntertwiningMap (α.tprod τ₀) :=
    ⟨endRaisedMap Q LinearMap.id, fun g ↦ LinearMap.ext fun v ↦ by
      change endRaisedMap Q LinearMap.id (τ₁ g v) =
        (α.tprod τ₀) g (endRaisedMap Q LinearMap.id v)
      symm
      refine endRaisedMap_covariant_at (W := ClassicalFPP.SectionFour.symmetricMatrices I ⊗[ℂ] (I → ℂ))
        A τ₀ (α.tprod τ₀) τ₀ τ₁ G H hGH hSource hTarget
        Q LinearMap.id LinearMap.id ?_ g (fun _ ↦ rfl) v
      intro k B w
      change (α.tprod τ₀) k (B ⊗ₜ[ℂ] w) =
        (ClassicalFPP.SectionFour.symmetricCongruence (G k) B) ⊗ₜ[ℂ] τ₀ k w
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hα]⟩
  have hJ : J ≠ 0 := by
    intro h
    let i : I := Classical.choice inferInstance
    let T : ClassicalFPP.SectionFour.symmetricMatrices I ⊗[ℂ] (I → ℂ) →ₗ[ℂ]
        ClassicalFPP.SectionFour.symmetricMatrices I := LinearMap.tensorComponent (LinearMap.proj i)
    have hc := congrArg T (DFunLike.congr_fun h (Pi.single i 1))
    change T (endRaisedMap Q LinearMap.id (Pi.single i 1)) = T 0 at hc
    rw [endRaisedMap_apply] at hc
    change T (∑ j, endTargetSymmetricMatrix (Pi.single i 1) j ⊗ₜ[ℂ] Pi.single j 1) = T 0 at hc
    simp only [T,map_sum,map_zero,LinearMap.tensorComponent_tmul,LinearMap.proj_apply] at hc
    have hc' : endTargetSymmetricMatrix (Pi.single i 1) i = 0 := by
      simpa [Pi.single_apply, eq_comm, Finset.sum_ite_eq] using hc
    have he := congrArg (fun B : ClassicalFPP.SectionFour.symmetricMatrices I ↦ B.val i i) hc'
    simp [endTargetSymmetricMatrix,endTargetMatrix] at he
  exact ClassicalFPP.SectionFour.exists_compactTensorContraction α τ₀ τ₁ J hJ

section CompactEvaluation

variable {K C H : Type*} [Group K] [Group C] [AddCommGroup H] [Module ℂ H]
  (r : C →* K) (ρ : Representation ℂ C H) (i : I)

/-- A compact reflection forces a fibre map to factor through the
active coordinate. The coefficient on that coordinate may be a vector
in an arbitrary space of inactive factors. -/
theorem endFibreMap_factors_through_axis
    (τ : Representation ℂ K (I → ℂ)) (f : IntertwiningMap (τ.comp r) ρ)
    (s : C) (a b : ℂ) (hab : a ≠ b)
    (hs : ∀ v, v i = 0 → τ (r s) v = a • v)
    (hρ : ∀ h : H, ρ s h = b • h) :
    f.toLinearMap = endSourceEvaluation i (f (Pi.single i 1)) := by
  have hzero (v : I → ℂ) (hv : v i = 0) : f v = 0 := by
    have h := f.isIntertwining (τ.comp r) ρ s v
    change f (τ (r s) v) = ρ s (f v) at h
    rw [hs v hv, map_smul, hρ] at h
    have he : (a - b) • f v = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab)
  apply LinearMap.ext
  intro v
  let w : I → ℂ := Pi.single i 1
  have h : (v - v i • w) i = 0 := by simp [w]
  have hh := hzero (v - v i • w) h
  rw [map_sub, map_smul] at hh
  exact sub_eq_zero.mp hh

/-- The two compact types have the same active coordinate under the
fine compact subgroup. Thus an evaluated target map is also a source
fibre map. -/
def endTargetFibreMap_as_source
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (f : IntertwiningMap (τ₁.comp r) ρ)
    (hf : f.toLinearMap = endSourceEvaluation i (f (Pi.single i 1)))
    (haxis : ∀ k v, (τ₀ (r k) v) i = (τ₁ (r k) v) i) : IntertwiningMap (τ₀.comp r) ρ :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap (τ₀.comp r) ρ (by
    intro k v
    have h := f.isIntertwining (τ₁.comp r) ρ k v
    change f (τ₁ (r k) v) = ρ k (f v) at h
    change f (τ₀ (r k) v) = ρ k (f v)
    rw [← h]
    exact (LinearMap.congr_fun hf _).trans
      ((congrArg (· • f (Pi.single i 1)) (haxis k v)).trans (LinearMap.congr_fun hf _).symm))

/-- The target evaluation lifts to the lower compact type through
algebraic Frobenius reciprocity. The same inducing vector occurs in
both evaluations, including when the inducing space has other factors. -/
theorem endSourceLift_of_compactReciprocity
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (π : Representation ℂ K S) (τ₀ τ₁ : Representation ℂ K (I → ℂ))
    (ε : IntertwiningMap (π.comp r) ρ)
    (hFrob : ∀ g : IntertwiningMap (τ₀.comp r) ρ,
      ∃ L : τ₀.IntertwiningMap π, ε.toLinearMap.comp L.toLinearMap = g.toLinearMap)
    (s : C) (a b : ℂ) (hab : a ≠ b)
    (hs : ∀ v, v i = 0 → τ₁ (r s) v = a • v)
    (hρ : ∀ h : H, ρ s h = b • h)
    (haxis : ∀ k v, (τ₀ (r k) v) i = (τ₁ (r k) v) i) :
    ∀ f : τ₁.IntertwiningMap π,
      ∃ (L : τ₀.IntertwiningMap π) (h : H),
        ε.toLinearMap.comp L.toLinearMap = endSourceEvaluation i h ∧
        ε.toLinearMap.comp f.toLinearMap = endSourceEvaluation i h := by
  intro f
  let f₀ : IntertwiningMap (τ₁.comp r) (π.comp r) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (r k)⟩
  let g := ε.comp f₀
  have hg := endFibreMap_factors_through_axis r ρ i τ₁ g s a b hab hs hρ
  let g₀ := endTargetFibreMap_as_source r ρ i τ₀ τ₁ g hg haxis
  obtain ⟨L, hL⟩ := hFrob g₀
  exact ⟨L, g (Pi.single i 1), hL.trans hg, hg⟩

end CompactEvaluation

section Transition

variable {K S T H : Type*} [Group K] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup H] [Module ℂ H]
  (π : Representation ℂ K S) (π' : Representation ℂ K T)
  (τ₀ τ₁ : Representation ℂ K (I → ℂ))
  (i : I) (ρ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
  (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
  (Γ' : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
  (ε : S →ₗ[ℂ] H) (ε' : T →ₗ[ℂ] H) (A : π.IntertwiningMap π')

/-- Algebraic compact reciprocity puts every target evaluation in the
image of the corresponding source evaluation. The two parabolic Lie
identities then prove injectivity on the entire target multiplicity. -/
theorem endWall_raised_multiplicity_injective
    (G H' : K → Matrix I I ℂ) (hGH : ∀ g, G g * H' g = 1)
    (hSource : ∀ g w, τ₀ g w = (G g).det ^ Fintype.card I • ((H' g).transpose *ᵥ w))
    (hTarget : ∀ g w, τ₁ g w = (G g).det ^ Fintype.card I • (G g *ᵥ w))
    (hΓ : ∀ g B v, π g (Γ (upperRightSymmetricLieMap B) v) = Γ (upperRightSymmetricLieMap
      (ClassicalFPP.SectionFour.symmetricCongruence (G g) B)) (π g v))
    (hsep : ∀ v w : S, (∀ g, ε (π g v) = ε (π g w)) → v = w)
    (x : ℂ)
    (hP : ∀ (Y : endLineStabilizer i) (v : S), ε (Γ ⟨Y.val,Y.property.1⟩ v) =
      endNormalizedInducingAction i ρ x Y (ε v))
    (hP' : ∀ (Y : endLineStabilizer i) (v : T), ε' (Γ' ⟨Y.val,Y.property.1⟩ v) =
      endNormalizedInducingAction i ρ (-x) Y (ε' v))
    (hK : ∀ (L : τ₀.IntertwiningMap π) (M : Matrix I I ℂ) w,
      Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (L w) =
        L (determinantDualAction (Fintype.card I : ℂ) M w))
    (hK' : ∀ (L : τ₀.IntertwiningMap π') (M : Matrix I I ℂ) w,
      Γ' ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (L w) =
        L (determinantDualAction (Fintype.card I : ℂ) M w))
    (hNorm : ∀ L : τ₀.IntertwiningMap π, ε'.comp (A.comp L).toLinearMap = ε.comp L.toLinearMap)
    (sign : ℂ) (hsign : sign ≠ 0)
    (hExchange : ∀ (B : ClassicalFPP.SectionFour.symmetricMatrices I) (v : S),
      A (Γ (upperRightSymmetricLieMap B) v) = sign • Γ' (upperRightSymmetricLieMap B) (A v))
    (hLift : ∀ f : τ₁.IntertwiningMap π,
      ∃ (L : τ₀.IntertwiningMap π) (h : H),
        ε.comp L.toLinearMap = endSourceEvaluation i h ∧ ε.comp f.toLinearMap = endSourceEvaluation i h)
    (hden : x + (Fintype.card I : ℂ) ≠ 0)
    (hnum : -x + (Fintype.card I : ℂ) ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp τ₁ π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨L,h,hL,hfEval⟩ := hLift f
  let Q := upperRightSymmetricAction Γ
  let J : τ₁.IntertwiningMap π :=
    (raisedSymmetricLinearMap Q L.toLinearMap).intertwiningMap_of_isIntertwiningMap τ₁ π
      (by intro g v; exact (raisedSymmetricVector_algebraic_covariant _ π τ₀ τ₁ G H' hGH hSource hTarget
        Q L.toLinearMap (fun g v ↦ (L.isIntertwining _ _ g v).symm) hΓ g v).symm)
  have hJ (v : I → ℂ) : J v = endTargetAmbientAction Γ L.toLinearMap v :=
    (endTargetAmbientAction_eq_raisedSymmetric Γ L.toLinearMap v).symm
  let d := x + (Fintype.card I : ℂ)
  have hJf : J = d • f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    apply hsep
    intro g
    change ε (π g (J w)) = ε (π g ((d • f) w))
    rw [← J.isIntertwining, ← (d • f).isIntertwining]
    let v := τ₁ g w
    change ε (J v) = ε (d • f v)
    have he := LinearMap.congr_fun hfEval v
    change ε (f v) = v i • h at he
    rw [hJ, symplectic_end_transition i ρ Γ ε L.toLinearMap x h hP (hK L) hL,
      map_smul, he, smul_smul]
  have hJzero (v : I → ℂ) : A (J v) = 0 := by
    rw [hJf, IntertwiningMap.smul_apply, map_smul]
    have hh : A (f v) = 0 := DFunLike.congr_fun hf v
    rw [hh, smul_zero]
  have hAJ (v : I → ℂ) : A (J v) = sign • endTargetAmbientAction Γ' (A.comp L).toLinearMap v := by
    rw [hJ]
    unfold endTargetAmbientAction
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hExchange (endTargetSymmetricMatrix v j) (L (Pi.single j 1))
  have hzero : sign • ((-x + (Fintype.card I : ℂ)) • h) = 0 := by
    let v : I → ℂ := Pi.single i 1
    have he := congrArg ε' (hAJ v)
    rw [hJzero, map_zero, map_smul,
      symplectic_end_transition i ρ Γ' ε' (A.comp L).toLinearMap (-x) h hP' (hK' (A.comp L))
        ((hNorm L).trans hL)] at he
    simpa [v] using he.symm
  have h0 : h = 0 := (smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hsign)).resolve_left hnum
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply hsep
  intro g
  change ε (π g (f v)) = ε (π g 0)
  rw [map_zero, map_zero, ← f.isIntertwining]
  have he := LinearMap.congr_fun hfEval (τ₁ g v)
  simpa [endSourceEvaluation, h0] using he

end Transition
end ClassicalFPP.SplitSymplecticEnd
