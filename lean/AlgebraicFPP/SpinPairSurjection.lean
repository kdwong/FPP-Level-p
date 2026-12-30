import AlgebraicFPP.SpinPlaneTopology
import AlgebraicFPP.SpanningCompactCurves

/-! A closed simultaneous realization of the coordinate plane groups
maps onto the given compact group and contains every paired sign. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open ABPTV CompactFactor Langlands.LinearAlgebraicGroups

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (K : CompactRealization A)

theorem spinPairMap_of_rotations
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hs : Submodule.span ℂ (Set.range D) = ⊤)
    (L : Subgroup (K.K × spinProduct n c))
    (hL : IsClosed (L : Set (K.K × spinProduct n c)))
    (hk : ∀ k, K.point k = 1 → (k,1) ∈ L)
    (hr : ∀ i, ∃ Z, RealLift (D i) Z ∧ ∀ t, ∃ k,
      K.point k = exponentialPoint Z t ∧ (k,spinRotation i t) ∈ L) :
    ∃ Ω : SpinPairMap n c K.K, ∀ g, (Ω.p g,Ω.q g) ∈ L := by
  let T := planeProduct n c
  let S := L ⊓ T.comap (MonoidHom.snd _ _)
  have hT : IsCompact (T : Set (spinProduct n c)) := planeProduct_compact n c
  have hC : IsCompact (S : Set (K.K × spinProduct n c)) := by
    have h₁ : IsClosed (S : Set (K.K × spinProduct n c)) :=
      hL.inter (hT.isClosed.preimage continuous_snd)
    exact (isCompact_univ.prod hT).of_isClosed_subset h₁ (fun _ hx ↦ ⟨Set.mem_univ _,hx.2⟩)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hC
  let p := (MonoidHom.fst _ _).comp S.subtype
  let q := (MonoidHom.snd _ _).comp S.subtype
  have hp : Function.Surjective p := by
    refine K.surjective_of_spanning_curves hc (Set.range D) hs p
      (continuous_fst.comp continuous_subtype_val) ?_ ?_
    · intro k h
      exact ⟨⟨(k,1),hk k h,T.one_mem⟩,rfl⟩
    · rintro _ ⟨i,rfl⟩
      obtain ⟨Z,hZ,h⟩ := hr i
      refine ⟨Z,hZ,fun t ↦ ?_⟩
      obtain ⟨k,hk',hm⟩ := h t
      exact ⟨⟨(k,spinRotation i t),hm,spinRotation_mem i t⟩,hk'⟩
  have hq (i : SpinPlanes n c) (t : ℝ) : spinRotation i t ∈ q.range := by
    obtain ⟨_,_,h⟩ := hr i
    obtain ⟨k,_,hm⟩ := h t
    exact ⟨⟨(k,spinRotation i t),hm,spinRotation_mem i t⟩,rfl⟩
  have hpair (e : Fin c ↪ Fin n) (s : Signs c) : ∃ g, q g = pairedSigns e s :=
    pairedSigns_of_rotations q.range hq e s
  choose lift hlift using hpair
  exact ⟨{ H := S, p := p, q := q, onto := hp, lift := lift, signs := hlift },
    fun g ↦ g.property.1⟩

end ClassicalFPP.SectionSeven.Axes
