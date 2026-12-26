import ClassicalFPP.RadicalRootBasisMatching
import ClassicalFPP.SectionSixShift

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k.comap Q.u.incl
local notation "T" => Q.noncompactRadicalSubspace
local notation "Roots" => Q.RadicalRoot

set_option maxHeartbeats 900000 in
/-- Any full-root basis of the nilradical yields a weight basis of the
noncompact summand by projecting its vectors and choosing a basis among
their images. -/
theorem exists_noncompactRadicalWeightBasis :
    ∃ (J : Type u) (_ : Fintype J) (b : Module.Basis J ℂ T) (μ : J → C.Weight),
      ∀ (j : J) (H : D.h),
        ⁅(C.includeCompact H : 𝔤), (((b j : T) : Q.u) : 𝔤)⁆ =
          μ j H • (((b j : T) : Q.u) : 𝔤) := by
  classical
  obtain ⟨bR, hbR⟩ := exists_radicalRootBasis (Q := Q)
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let e := Q.radicalCartanEquiv
  let p := (LinearMap.snd ℂ K T).comp e.symm.toLinearMap
  let A (H : D.h) : Module.End ℂ T :=
    RationalComodule.lieAction (B := B) T (C.tangent H)
  let d (H : D.h) : Module.End ℂ Q.u :=
    Q.radicalAction (LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic)
      (C.includeCompact H))
  have hd (H : D.h) (v : Q.u) :
      (d H v : 𝔤) = ⁅(C.includeCompact H : 𝔤), (v : 𝔤)⁆ := Q.radical_lie _ _
  have hA (H : D.h) (t : T) :
      (((A H t : T) : Q.u) : 𝔤) = ⁅(C.includeCompact H : 𝔤), ((t : Q.u) : 𝔤)⁆ := by
    dsimp only [A]
    rw [SectionSix.noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints,
      C.tangent_eq, C.include_eq]
  have hp (H : D.h) (v : Q.u) : p (d H v) = A H (p v) := by
    obtain ⟨⟨k, t⟩, rfl⟩ := e.surjective v
    have hk : d H (k : Q.u) ∈ K := by
      change (d H (k : Q.u) : 𝔤) ∈ P.k
      rw [hd, C.include_eq]
      exact P.k.lie_mem ((H : P.k).property) k.property
    let k' : K := ⟨d H (k : Q.u), hk⟩
    have ht : d H (t : Q.u) = (A H t : Q.u) :=
      Subtype.ext ((hd H t).trans (hA H t).symm)
    have hde : d H (e (k, t)) = e (k', A H t) := by
      change d H (Q.radicalCartanEquiv (k, t)) = Q.radicalCartanEquiv (k', A H t)
      rw [Q.radicalCartanEquiv_apply, Q.radicalCartanEquiv_apply, map_add, ht]
    simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, hde, e.symm_apply_apply, LinearMap.snd_apply]
  have hsurj : Function.Surjective p := fun t ↦
    ⟨e (0, t), by simp [p]⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (p ∘ bR)) := by
    rw [Set.range_comp, ← Submodule.map_span, bR.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj]
  let J := ↥((linearIndepOn_empty ℂ (id : T → T)).extend (Set.empty_subset (Set.range (p ∘ bR))))
  let b : Module.Basis J ℂ T := Module.Basis.ofSpan hspan
  have hmem (j : J) : b j ∈ Set.range (p ∘ bR) :=
    Module.Basis.ofSpan_subset hspan (Set.mem_range_self j)
  choose α hα using hmem
  letI : Finite J := Module.Finite.finite_basis b
  refine ⟨J, Fintype.ofFinite J, b, fun j ↦ C.root (α j).1, ?_⟩
  intro j H
  have hEig : d H (bR (α j)) = C.root (α j).1 H • bR (α j) := by
    apply Subtype.ext
    rw [hd]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hbR (α j)) (C.includeCompact H)
  have hb : A H (b j) = C.root (α j).1 H • b j := by
    rw [← hα j, Function.comp_apply]
    rw [← hp, hEig, map_smul]
  rw [← hA H (b j), hb]
  rfl

end ClassicalFPP.BottomLayerCartan
