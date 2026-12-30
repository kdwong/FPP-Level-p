import ClassicalFPP.SectionNineProjection
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.RationalSemisimple

/-! Projections onto the constituents of a rational restriction separate vectors. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

open RationalComodule
variable {G K U V W Y : Type} [Group G] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {π : Representation ℂ G U} {ρ : Representation ℂ G V}
  {σ : Representation ℂ G W} {ι : K →* G}

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  (D : CompactWeightData P) (X : HC.{0} R.pair)


private theorem sep : SeparatingPointFamily fun k ↦ (R.pointsEquiv k).ofConv := by
  intro x y h
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  exact h k

theorem branches_of_rational {ι : R.K →* G} (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (h : ∃ c : RationalRepresentation A₀ U, R.action c = π.comp ι)
    {B : CompactType A₀ → Prop}
    (hB : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action δ.action) (π.comp ι),
      f.toLinearMap ≠ 0 → B δ) :
    Branches R ι π B := by
  obtain ⟨c,hc⟩ := h
  unfold Branches
  rw [← hc] at hB ⊢
  rw [← top_le_iff,← CompactType.iSup_isotypic_eq_top c hA]
  refine iSup_le fun δ ↦ ?_
  by_cases ho : δ.Occurs c
  · obtain ⟨f,hf⟩ := ho
    apply le_iSup_of_le δ
    apply le_iSup_of_le (hB δ (R.homEquiv δ.action c f) hf)
    exact (R.isotypic_eq δ.action c).ge
  rw [δ.isotypic_eq_bot_of_absent c ho]
  exact bot_le

open Representation in
theorem split_simple {K : Type} [Group K] {τ : Representation ℂ K U} {ν : Representation ℂ K V}
    [IsIrreducible τ] [IsSemisimpleRepresentation ν] (a : τ.IntertwiningMap ν)
    (ha : a.toLinearMap ≠ 0) : ∃ p : ν.IntertwiningMap τ, ∀ x, p (a x) = x := by
  have hi : Function.Injective a := (IsIrreducible.injective_or_eq_zero a).resolve_right
    fun e ↦ ha (congrArg IntertwiningMap.toLinearMap e)
  let i := IntertwiningMap.equivLinearMapAsModule τ ν a
  let _ := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ν).mp inferInstance
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property (R := MonoidAlgebra ℂ K) i
    (show Function.Injective i from hi) (LinearMap.id (M := τ.asModule))
  exact ⟨(IntertwiningMap.equivLinearMapAsModule ν τ).symm p,fun u ↦ LinearMap.congr_fun hp u⟩

theorem lowestRestriction_of_rational
    (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    {ν : Representation ℂ R.K V} (h : ∃ c : RationalRepresentation A₀ V, R.action c = ν)
    (hL : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action δ.action) ν,
      f.toLinearMap ≠ 0 → D.IsLowestJoint R X.obj.toJointRepresentation δ) :
    LowestRestriction R D X ν := by
  obtain ⟨c,rfl⟩ := h
  let _ := c
  let _ : Representation.IsSemisimpleRepresentation (R.action c) := by
    rw [R.action_eq_points]
    exact restriction_semisimple _ (sep R) hA c
  let S : Submodule ℂ V :=
    ⨅ δ : CompactType A₀, ⨅ (_ : D.IsLowestJoint R X.obj.toJointRepresentation δ),
      ⨅ f : Representation.IntertwiningMap (R.action c) (R.action δ.action), LinearMap.ker f.toLinearMap
  have mem (v : V) : v ∈ S ↔ ∀ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ →
      ∀ f : Representation.IntertwiningMap (R.action c) (R.action δ.action), f v = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]; rfl
  intro v hv
  by_contra! hn
  have hS : v ∈ S := (mem v).mpr hn
  have hst (k : R.K) (x : V) (hx : x ∈ S) :
      atPoint (R.pointsEquiv k).ofConv c x ∈ S := by
    refine (mem _).mpr fun δ hδ f ↦ ?_
    rw [← show R.action c k x = atPoint (R.pointsEquiv k).ofConv c x from R.action_apply c k x]
    exact (LinearMap.congr_fun (f.isIntertwining' k) x).trans
      (by simp only [LinearMap.comp_apply,(show f.toLinearMap x = 0 from (mem x).mp hx δ hδ f), map_zero])
  let T := subcomoduleOfSeparatingPoints _ (sep R) c S hst
  let _ : Nontrivial T := nontrivial_of_ne ⟨v,hS⟩ 0 fun e ↦ hv (congrArg Subtype.val e)
  let _ := T.instComodule
  obtain ⟨δ,f,hf⟩ := exists_occurring_compactType T.instComodule
  let _ := δ.action
  let a := R.homEquiv δ.action c (T.subtype.comp f)
  have ha : a.toLinearMap ≠ 0 := fun e ↦
    hf (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun e x))
  have hδ := hL δ a ha
  let _ := compact_irreducible R δ
  obtain ⟨p,hp⟩ := split_simple a ha
  apply hf
  apply LinearMap.ext
  intro u
  have hz : p (a u) = 0 := (mem _).mp (f u).property δ hδ p
  have hu := (hp u).symm.trans hz
  exact (congrArg f.toLinearMap hu).trans f.toLinearMap.map_zero

end ClassicalFPP.SectionNine
