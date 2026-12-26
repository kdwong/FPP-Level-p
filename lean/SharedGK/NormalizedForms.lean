import SharedGK.SignatureIndices

/-! The normalized signature inclusion for each fixed ambient Hermitian form. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP
set_option autoImplicit false

section
universe u
variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {a : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {S : Submodule ℂ W} {T : Submodule ℂ V} {c : ℝ}

/-- A positive change of normalization leaves the two indices unchanged. -/
theorem inertia_real_smul_of_pos (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (S : Submodule ℂ W) (hc : 0 < c) : inertia ((c : ℂ) • b) S = inertia b S := by
  have h (s : ℝ) :
      definiteDimensions ((c : ℂ) • b) S s = definiteDimensions b S s := by
    ext n
    simp only [definiteDimensions, Set.mem_ofPred_eq, LinearMap.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_left_comm s c, mul_pos_iff_of_pos_left hc]
  exact Prod.ext (congrArg sSup (h 1)) (congrArg sSup (h (-1)))

/-- Agreement of the signs on one positive vector fixes the orientation
of the normalization for all types. -/
theorem BottomLayerFormEmbedding.scalar_pos (e : BottomLayerFormEmbedding b a c S T)
    (v : S) (hb : 0 < (b (v : W) (v : W)).re)
    (ha : 0 < (a (e.map v : V) (e.map v : V)).re) : 0 < c := by
  rw [e.form_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha
  exact (mul_pos_iff_of_pos_right hb).mp ha

end

namespace ABPTV
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "E" => ambientIdentity C.ambient_isLinearlyReductive P
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree



theorem IsLeviForm.real_smul (W : GK.{0} J) {b : W.V →ₗ⋆[ℂ] W.V →ₗ[ℂ] ℂ}
    (hb : IsLeviForm C W b) {c : ℝ} (hc : c ≠ 0) :
    IsLeviForm C W ((c : ℂ) • b) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  obtain ⟨hs, ⟨hl, hr⟩, hg, hk⟩ := hb
  refine ⟨⟨?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v w
    change starRingEnd ℂ ((c : ℂ) * b v w) = (c : ℂ) * b w v
    rw [map_mul, hs.eq]
    simp
  · intro v hv
    exact hl v fun w ↦ (mul_eq_zero.mp (show (c : ℂ) * b v w = 0 from hv w)).resolve_left hc'
  · intro w hw
    exact hr w fun v ↦ (mul_eq_zero.mp (show (c : ℂ) * b v w = 0 from hw v)).resolve_left hc'
  · intro X v w
    exact congrArg ((c : ℂ) * ·) (hg X v w)
  · intro k v w
    exact congrArg ((c : ℂ) * ·) (hk k v w)

/-- For a fixed nondegenerate invariant ambient form there is one invariant
Levi form for which every bottom-layer embedding is isometric. The two
indices compare without any further choice of sign. -/
theorem SignatureInclusion.normalized (Y : HC.{0} H) (W : HC.{0} J)
    {μ ξ : C.Weight} {U : Submodule ℂ Y.obj.V}
    (hs : SignatureInclusion C Y W μ ξ U) (hc : HermitianCorrespondence C Y W)
    (a : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (ha : JointForm (P := P) R (ambientJoint C Y) a) :
    ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight),
      W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
      C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
        ∃ e : BottomLayerFormEmbedding b a 1
          (isotypic ((L).action τ.action) W.obj.compactAction)
          (isotypic ((R).action σ.action) Y.obj.compactAction),
          (∀ v, (e.map v : Y.obj.V) ∈ U) ∧
          inertia b (isotypic ((L).action τ.action) W.obj.compactAction) ≤
            inertia a (isotypic ((R).action σ.action) Y.obj.compactAction ⊓ U) ∧
          inertia a (isotypic ((R).action σ.action) Y.obj.compactAction ⊓ U) ≤
            inertia a (isotypic ((R).action σ.action) Y.obj.compactAction) := by
  obtain ⟨b, hb⟩ := hc.mp ⟨a, ha⟩
  obtain ⟨c, hn, he⟩ := hs a b ha hb
  refine ⟨(c : ℂ) • b, IsLeviForm.real_smul C W.obj hb hn, ?_⟩
  intro τ Δ ho ht hd σ hσ
  obtain ⟨e, hu, hi⟩ := (he τ Δ ho ht hd).2 σ hσ
  refine ⟨⟨e.map, e.injective, ?_⟩, hu, hi⟩
  intro v w
  rw [Complex.ofReal_one, one_mul]
  exact e.form_eq v w

end ABPTV
end ClassicalFPP
