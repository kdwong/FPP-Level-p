import ClassicalFPP.SectionFourCentralOrdinaryRelativeGeometry

/-! Identification of the induction radical with the positive root nilradical. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading
local notation "N" => centralOriginalOrdinaryRelativeData s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ g :=
  isKilling_complexification
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The adjoint radical in the relative induction datum is exactly the
positive root nilradical, as a subspace of the original Lie algebra. -/
theorem centralOriginalOrdinaryRadicalEmbedding_range :
    LinearMap.range (N).radicalEmbedding = (U).toSubmodule := by
  rw [(N).radical_range]
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (centralOriginalOrdinaryLeviProjection_kernel
      s hs hpos μ hμ hlen hform y).mp hy
  · intro hx
    let y : S := ⟨x,
      (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform) hx⟩
    refine ⟨y, ?_, rfl⟩
    exact (centralOriginalOrdinaryLeviProjection_kernel
      s hs hpos μ hμ hlen hform y).mpr hx

private def centralOriginalOrdinaryRadicalEmbeddingToPositive :
    (N).radical.V →ₗ[ℂ] U where
  toFun v := ⟨(N).radicalEmbedding v, by
    change (N).radicalEmbedding v ∈ (U).toSubmodule
    rw [← centralOriginalOrdinaryRadicalEmbedding_range s hs hpos μ hμ hlen hform]
    exact ⟨v, rfl⟩⟩
  map_add' v w := Subtype.ext (map_add (N).radicalEmbedding v w)
  map_smul' z v := Subtype.ext (map_smul (N).radicalEmbedding z v)

/-- The inherited radical and the original positive root nilradical are
linearly identical through their embeddings in the symplectic Lie algebra. -/
def centralOriginalOrdinaryRadicalEquiv : (N).radical.V ≃ₗ[ℂ] U := by
  let f := centralOriginalOrdinaryRadicalEmbeddingToPositive s hs hpos μ hμ hlen hform
  apply LinearEquiv.ofBijective f
  constructor
  · intro v w hv
    apply (N).radical_injective
    have he := congrArg (fun y : U ↦ (y : g)) hv
    exact he
  · intro x
    have hx : x.val ∈ LinearMap.range (N).radicalEmbedding := by
      rw [centralOriginalOrdinaryRadicalEmbedding_range s hs hpos μ hμ hlen hform]
      exact x.property
    obtain ⟨v, hv⟩ := hx
    refine ⟨v, Subtype.ext ?_⟩
    exact hv

/-- The transported radical action is the original adjoint action on
the positive root nilradical. -/
theorem centralOriginalOrdinaryRadicalEquiv_action
    (x : S) (v : (N).radical.V) :
    centralOriginalOrdinaryRadicalEquiv s hs hpos μ hμ hlen hform
        ((N).radical.action x v) =
      centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform x
        (centralOriginalOrdinaryRadicalEquiv s hs hpos μ hμ hlen hform v) := by
  apply Subtype.ext
  exact (N).radical_action x v

/-- The trace in ordinary normalization is the adjoint trace on the
original positive root nilradical. -/
theorem centralOriginalOrdinaryRadical_trace (x : S) :
    LinearMap.trace ℂ (N).radical.V ((N).radical.action x) =
      LinearMap.trace ℂ U
        (centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform x) := by
  let e := centralOriginalOrdinaryRadicalEquiv s hs hpos μ hμ hlen hform
  have he : e.conj ((N).radical.action x) =
      centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform x := by
    apply LinearMap.ext
    intro v
    have h := centralOriginalOrdinaryRadicalEquiv_action
      s hs hpos μ hμ hlen hform x (e.symm v)
    simpa only [e, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using h
  rw [← LinearMap.trace_conj' ((N).radical.action x) e, he]

end ClassicalFPP.SectionFour
